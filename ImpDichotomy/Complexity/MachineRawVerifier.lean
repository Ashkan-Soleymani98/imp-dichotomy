import ImpDichotomy.Complexity.MachineRawConstraints
import ImpDichotomy.Complexity.MachineTermValidation
import ImpDichotomy.Complexity.MachineUnboundedParser

/-!
# A complete verifier for raw parsed input and an assignment array

Constraint-table checks enforce names, arities and declared-variable bounds;
separate actual machines check all factor bounds and degree. Success therefore
implies recoverability as an original dependent input. The decoder-to-verifier
pipeline handles every external input word, with a proved rejecting fallback.
Only one-hot certificate decoding remains outside this pipeline.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace RawVerifierMachine

variable {D : Type} [Fintype D] [DecidableEq D]

def encoding : FinEncoding (BinaryInput.Unbounded.InputData × List D) :=
  ProductMachine.encoding UnboundedParserMachine.inputEncoding (IndexedConstraintMachine.valuesEncoding (D := D))

noncomputable def verify (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient)
    (pair : BinaryInput.Unbounded.InputData × List D) : Bool :=
  decide (pair.2.length = pair.1.1.length) &&
    (RawConstraintMachine.checkAll Γ (pair.1.2.1, pair.2) &&
      (TermValidationMachine.termsCheck d (pair.1.2.2, pair.1.1.length) &&
        decide ((LabeledPolynomialMachine.evaluate label (pair.1.2.2, pair.2)).numerator ≠ 0)))

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (verify Γ d label) := by
  let eC := UnboundedParserMachine.constraintListEncoding
  let eT := UnboundedParserMachine.termListEncoding
  let eV := IndexedConstraintMachine.valuesEncoding (D := D)
  let eDecl := UnboundedParserMachine.declarationEncoding
  let eBody := ProductMachine.encoding eC eT
  have hdata := productFirstTotalComputableInPolyTime UnboundedParserMachine.inputEncoding eV
  have hvalues := productSecondTotalComputableInPolyTime UnboundedParserMachine.inputEncoding eV
  have hds := MachineComposition.comp hdata (productFirstTotalComputableInPolyTime eDecl eBody)
  have hdecl := MachineComposition.comp hds (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hbody := MachineComposition.comp hdata (productSecondTotalComputableInPolyTime eDecl eBody)
  have hcs := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime eC eT)
  have hts := MachineComposition.comp hbody (productSecondTotalComputableInPolyTime eC eT)
  have hlen := MachineComposition.comp hvalues (ListLengthMachine.computableInPolyTime (singletonEncoding D))
  have hlenCheck := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlen hdecl)
    natEqualityComputableInPolyTime
  have hcsCheck := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hvalues)
    (RawConstraintMachine.checkAllComputableInPolyTime Γ)
  have hvalid := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hts hdecl)
    (TermValidationMachine.termsComputableInPolyTime d)
  have hnonzero := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hts hvalues)
    (LabeledPolynomialMachine.nonzeroComputableInPolyTime label)
  have htermCheck := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hvalid hnonzero)
    BooleanListMachine.andComputableInPolyTime
  have hbodyCheck := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcsCheck htermCheck)
    BooleanListMachine.andComputableInPolyTime
  simpa only [Function.comp_def, verify] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlenCheck hbodyCheck) BooleanListMachine.andComputableInPolyTime

theorem valid_of_verify (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient)
    (raw : BinaryInput.Unbounded.InputData) (values : List D)
    (h : verify Γ d label (raw, values) = true) : BinaryInput.Unbounded.Valid Γ d raw := by
  obtain ⟨hlen, hc, ht, _⟩ := (by
    simpa only [verify, Bool.and_eq_true, decide_eq_true_eq] using h)
  constructor
  · intro c hmem
    have hv := RawConstraintMachine.valid_of_checkAll Γ raw.2.1 values hc c hmem
    simpa only [hlen] using hv
  · exact (TermValidationMachine.termsCheck_eq_true_iff d _).mp ht

theorem verify_erased (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient)
    (q : Input Γ d) (values : List D) :
    verify Γ d label (BinaryInput.Unbounded.eraseInput q, values) =
      nonmembershipVerifier (fun a => (label a).value) q values := by
  apply Bool.eq_iff_iff.mpr
  by_cases hlen : values.length = q.declarations.length
  · let assignment := certificateAssignment q values hlen
    have hlookup : ∀ i, values[i.val]? = some (assignment i) := InternalVerifierMachine.certificateAssignment_lookup q values hlen
    have hc := RawConstraintMachine.checkAll_erased_of_lookup Γ values assignment hlookup q.constraints
    have hp := LabeledPolynomialMachine.nonzero_prepared_of_lookup label values assignment hlookup q.polynomial
    have ht : TermValidationMachine.termsCheck d
        (q.polynomial.terms.map BinaryInput.Unbounded.eraseTerm, q.declarations.length) = true :=
      (TermValidationMachine.termsCheck_eq_true_iff d _).mpr (BinaryInput.Unbounded.valid_erase Γ d q).2
    rw [nonmembershipVerifier, dif_pos hlen]
    simp only [verify, BinaryInput.Unbounded.eraseInput, hlen, decide_true, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [hc, ht]
    simp only [true_and, decide_eq_true_eq] at hp ⊢
    have hmap : q.polynomial.terms.map BinaryInput.Unbounded.eraseTerm =
        q.polynomial.terms.map IndexedPolynomialMachine.prepareTerm := rfl
    rw [hmap, hp]
    simp only [List.all_eq_true, constraintCheck_eq_true, assignment, Function.comp_def]
  · simp [verify, BinaryInput.Unbounded.eraseInput, nonmembershipVerifier, hlen]

theorem verify_eq_validated (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient)
    (raw : BinaryInput.Unbounded.InputData) (values : List D) :
    verify Γ d label (raw, values) =
      match BinaryInput.Unbounded.validate Γ d raw with
      | none => false
      | some q => nonmembershipVerifier (fun a => (label a).value) q values := by
  cases hv : BinaryInput.Unbounded.validate Γ d raw with
  | some q =>
    have he := BinaryInput.Unbounded.erase_of_validate Γ d raw q hv
    rw [← he]
    exact verify_erased Γ d label q values
  | none =>
    apply Bool.eq_false_iff.mpr
    intro h
    have hvalid := valid_of_verify Γ d label raw values h
    simp only [BinaryInput.Unbounded.validate, dif_pos hvalid, reduceCtorEq] at hv

def emptyInput : BinaryInput.Unbounded.InputData := ([], ([], []))

theorem verify_empty (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient) (values : List D) :
    verify Γ d label (emptyInput, values) = false := by
  simp [verify, emptyInput, LabeledPolynomialMachine.evaluate, IndexedPolynomialMachine.evaluate,
    AssignedPolynomialMachine.sumValues, FoldMachine.fold_nil, RationalCoefficient.rawZero]

noncomputable def bitsVerifier (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient)
    (pair : Bits × List D) : Bool :=
  verify Γ d label ((BinaryInput.Unbounded.inputCodec.decode pair.1).getD emptyInput, pair.2)

noncomputable def bitsComputableInPolyTime (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding (IndexedConstraintMachine.valuesEncoding (D := D)))
      finEncodingBoolBool (bitsVerifier Γ d label) := by
  let eV := IndexedConstraintMachine.valuesEncoding (D := D)
  have hb := productFirstTotalComputableInPolyTime bitsEncoding eV
  have hv := productSecondTotalComputableInPolyTime bitsEncoding eV
  have hd := MachineComposition.comp hb UnboundedParserMachine.decodeComputableInPolyTime
  have hg := MachineComposition.comp hd (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding emptyInput)
  simpa only [Function.comp_def, bitsVerifier] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hv) (computableInPolyTime Γ d label)

theorem bitsVerifier_eq (Γ : Language D) (d : ℕ) (label : D → RationalCoefficient)
    (input : Bits) (values : List D) :
    bitsVerifier Γ d label (input, values) =
      match (BinaryInput.inputCodec Γ d).decode input with
      | none => false
      | some q => nonmembershipVerifier (fun a => (label a).value) q values := by
  unfold bitsVerifier
  rw [BinaryInput.Unbounded.input_decode_eq_validated Γ d input]
  cases hd : BinaryInput.Unbounded.inputCodec.decode input with
  | none => simpa only [hd, Option.getD_none, Option.bind_none] using verify_empty Γ d label values
  | some raw => simpa only [hd, Option.getD_some, Option.bind_some] using verify_eq_validated Γ d label raw values

end RawVerifierMachine

end ImpDichotomy.Complexity

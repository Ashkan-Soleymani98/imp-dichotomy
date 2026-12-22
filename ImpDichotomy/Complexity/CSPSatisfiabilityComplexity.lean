import ImpDichotomy.Complexity.NPClosure
import ImpDichotomy.Complexity.MachineInputValidation
import ImpDichotomy.Complexity.MachineUnboundedEncoder
import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineBinaryVerifier
import ImpDichotomy.Complexity.CSPInputLanguage

/-!
# Genuine NP membership of the concrete finite-CSP language

An actual parser/writer machine replaces the ignored degree-zero query by
the constant one. Malformed inputs map to a malformed word. Nonvanishing of
one is exactly existence of a solution, so the checked ideal-nonmembership
verifier and the checked NP closure theorem give the CSP certificate bound
and runtime. Empty carriers, nullary constraints and zero variables are kept.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace CSPQueryMachine

def onePolynomial (X : Type) : SparsePolynomial X 0 :=
  ⟨[⟨RationalCoefficient.ofRat 1, [], by simp⟩]⟩

@[simp] theorem onePolynomial_value {X : Type} (assignment : X → ℚ) :
    (onePolynomial X).value assignment = 1 := by
  simp [onePolynomial, SparsePolynomial.value, Term.value, monomialValue]

@[simp] theorem onePolynomial_toMvPolynomial (X : Type) :
    (onePolynomial X).toMvPolynomial = 1 := by
  simp [onePolynomial, SparsePolynomial.toMvPolynomial, Term.toMvPolynomial,
    monomialPolynomial]

def oneInput {D : Type} {Γ : Language D} (q : Input Γ 0) : Input Γ 0 :=
  ⟨q.declarations, q.constraints, onePolynomial _⟩

theorem oneInput_nonmembership_iff {D : Type} {Γ : Language D}
    (q : Input Γ 0) (label : D → ℚ) :
    (oneInput q).polynomial.toMvPolynomial ∉ (oneInput q).instance.vanishingIdeal label ↔
      q.instance.Solutions.Nonempty := by
  rw [not_mem_vanishingIdeal_iff]
  simp only [oneInput, onePolynomial_toMvPolynomial, evaluate, map_one, ne_eq,
    one_ne_zero, not_false_eq_true, and_true]
  rfl

def replace (raw : BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData :=
  (raw.1, (raw.2.1, [(RationalCoefficient.ofRat 1, [])]))

theorem erase_oneInput {D : Type} {Γ : Language D} (q : Input Γ 0) :
    BinaryInput.Unbounded.eraseInput (oneInput q) =
      replace (BinaryInput.Unbounded.eraseInput q) := rfl

noncomputable def replaceComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding
      UnboundedParserMachine.inputEncoding replace := by
  let eD := UnboundedParserMachine.declarationEncoding
  let eC := UnboundedParserMachine.constraintListEncoding
  let eT := UnboundedParserMachine.termListEncoding
  have hd := productFirstTotalComputableInPolyTime eD (ProductMachine.encoding eC eT)
  have ht := productSecondTotalComputableInPolyTime eD (ProductMachine.encoding eC eT)
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime eC eT)
  have hone := constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding eT
    [(RationalCoefficient.ofRat 1, [])]
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hone)

noncomputable def candidate (bits : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode
    (replace ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], []))))

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding candidate := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have hr := MachineComposition.comp hd replaceComputableInPolyTime
  exact MachineComposition.comp hr UnboundedEncoderMachine.computableInPolyTime

noncomputable def map {D : Type} (Γ : Language D) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck Γ 0 bits then candidate bits else []

noncomputable def computableInPolyTime {D : Type} (Γ : Language D) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ 0) candidateComputableInPolyTime
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding [])

theorem map_on_input {D : Type} (Γ : Language D) (q : Input Γ 0) :
    map Γ ((BinaryInput.inputCodec Γ 0).encode q) =
      (BinaryInput.inputCodec Γ 0).encode (oneInput q) := by
  rw [map, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase Γ 0 q]
  simp only [candidate, PrefixCodec.decode_encode, Option.getD_some]
  rw [← erase_oneInput, ← BinaryInput.Unbounded.input_encode_erase]

theorem input_decode_nil {D : Type} (Γ : Language D) :
    (BinaryInput.inputCodec Γ 0).decode [] = none := by
  rfl

theorem correct {D : Type} (Γ : Language D) (label : D → ℚ) (bits : Bits) :
    bits ∈ CSPBinary.satisfiabilityLanguage Γ ↔
      map Γ bits ∈ BinaryInput.nonmembershipLanguage Γ 0 label := by
  cases hq : (BinaryInput.inputCodec Γ 0).decode bits with
  | none =>
    simp only [map, InputValidationMachine.bitsCheck_eq, hq, Option.isSome_none, if_false]
    simp [CSPBinary.satisfiabilityLanguage, BinaryInput.nonmembershipLanguage, hq, input_decode_nil]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff Γ 0 bits q).mp hq
    rw [heq, CSPBinary.encode_mem_satisfiabilityLanguage, map_on_input,
      BinaryInput.encode_mem_nonmembershipLanguage]
    exact (oneInput_nonmembership_iff q label).symm

noncomputable def reduction {D : Type} (Γ : Language D) (label : D → ℚ) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage Γ)
      (BinaryInput.nonmembershipLanguage Γ 0 label) where
  map := map Γ
  time := ⟨computableInPolyTime Γ⟩
  correct := correct Γ label

end CSPQueryMachine

namespace CSPBinary

theorem satisfiabilityLanguage_inNP {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}
    (Γ : Language D) (enumeration : D ≃ Fin k) : InNP (satisfiabilityLanguage Γ) :=
  InNP.of_manyOneReduction (CSPQueryMachine.reduction Γ (fun _ => 0))
    (nonmembershipLanguage_inNP Γ 0 enumeration (fun _ => 0))

theorem unsatisfiabilityLanguage_inCoNP {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}
    (Γ : Language D) (enumeration : D ≃ Fin k) : InCoNP (unsatisfiabilityLanguage Γ) := by
  simpa only [InCoNP, unsatisfiabilityLanguage, compl_compl] using
    satisfiabilityLanguage_inNP Γ enumeration

end CSPBinary

end ImpDichotomy.Complexity

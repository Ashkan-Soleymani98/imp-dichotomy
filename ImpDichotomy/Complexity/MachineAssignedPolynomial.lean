import ImpDichotomy.Complexity.MachineConstantWord
import ImpDichotomy.Complexity.MachineListMap
import ImpDichotomy.Complexity.MachineFoldRawCompatibility
import ImpDichotomy.Complexity.MachineRawFractionZero

/-!
# Machine-certified arithmetic evaluation after factor values are supplied

An assigned term stores its coefficient and the actual rational value of each
factor occurrence. The machine multiplies the factors, multiplies the
coefficient, sums the terms and tests the resulting numerator. All loops and
arithmetic have concrete polynomial-time certificates in this explicit
nested encoding. Preparing these values from variable indices, checking the
CSP certificate and decoding the external input remain separate obligations.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def foldFromFixedComputableInPolyTime {A S : Type}
    (eA : FinEncoding A) (eS : FinEncoding S) (step : A × S → S) (initial : S)
    (hfold : TM2ComputableInPolyTime (FoldMachine.inputEncoding eA eS) eS
      (fun pair => FoldMachine.fold step pair.1 pair.2)) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding eA) eS
      (fun xs => FoldMachine.fold step xs initial) := by
  have hinit := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime (FoldMachine.listEncoding eA))
    (constantEncodedComputableInPolyTime (FoldMachine.listEncoding eA) eS initial)
  simpa only [Function.comp_def] using MachineComposition.comp hinit hfold

namespace AssignedPolynomialMachine

abbrev AssignedTerm := RationalCoefficient × List RationalCoefficient

def termEncoding : FinEncoding AssignedTerm :=
  ProductMachine.encoding RawFractionMachine.encoding (FoldMachine.listEncoding RawFractionMachine.encoding)

def termValue (term : AssignedTerm) : RationalCoefficient :=
  term.1.rawMul (rawMonomialValue id term.2)

def sumValues (values : List RationalCoefficient) : RationalCoefficient :=
  FoldMachine.fold (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2)
    values .rawZero

def evaluate (terms : List AssignedTerm) : RationalCoefficient := sumValues (terms.map termValue)

def encoding : FinEncoding (List AssignedTerm) := FoldMachine.listEncoding termEncoding

noncomputable def productComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding RawFractionMachine.encoding)
      RawFractionMachine.encoding (rawMonomialValue id) := by
  have h := foldFromFixedComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2) .rawOne
    RawFractionFoldMachine.rawMulComputableInPolyTime
  have heq : (fun xs => FoldMachine.fold
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2) xs .rawOne) =
      rawMonomialValue id := by
    funext xs
    simpa only [List.map_id] using RawFractionFoldMachine.rawMonomial_fold id xs
  rw [heq] at h
  exact h

noncomputable def sumComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding RawFractionMachine.encoding)
      RawFractionMachine.encoding sumValues :=
  foldFromFixedComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2) .rawZero
    RawFractionFoldMachine.rawAddComputableInPolyTime

noncomputable def termComputableInPolyTime :
    TM2ComputableInPolyTime termEncoding RawFractionMachine.encoding termValue := by
  have hc := productFirstComputableInPolyTime RawFractionMachine.encoding
    (FoldMachine.listEncoding RawFractionMachine.encoding) .separator
  have hfactors := productSecondComputableInPolyTime RawFractionMachine.encoding
    (FoldMachine.listEncoding RawFractionMachine.encoding) .separator
  have hp := MachineComposition.comp hfactors productComputableInPolyTime
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hp
  have h := MachineComposition.comp hpair RawFractionMachine.rawMulComputableInPolyTime
  simpa only [Function.comp_def, termValue, termEncoding] using h

noncomputable def evaluateComputableInPolyTime :
    TM2ComputableInPolyTime encoding RawFractionMachine.encoding evaluate := by
  have hm := encodedListMapComputableInPolyTime termEncoding RawFractionMachine.encoding
    termValue termComputableInPolyTime
  simpa only [Function.comp_def, evaluate] using MachineComposition.comp hm sumComputableInPolyTime

noncomputable def nonzeroComputableInPolyTime :
    TM2ComputableInPolyTime encoding finEncodingBoolBool
      (fun terms => decide ((evaluate terms).numerator ≠ 0)) :=
  MachineComposition.comp evaluateComputableInPolyTime RawFractionZeroMachine.computableInPolyTime

def assignTerm {X : Type} {d : ℕ} (assignment : X → RationalCoefficient) (term : Term X d) : AssignedTerm :=
  (term.coefficient, term.factors.map assignment)

theorem rawMonomialValue_id_map {X : Type} (assignment : X → RationalCoefficient) (xs : List X) :
    rawMonomialValue id (xs.map assignment) = rawMonomialValue assignment xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, rawMonomialValue, id_eq, ih]

@[simp] theorem termValue_assignTerm {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (term : Term X d) : termValue (assignTerm assignment term) = term.rawValue assignment := by
  simp only [termValue, assignTerm, rawMonomialValue_id_map, Term.rawValue]

/-- Exact equality of unreduced numerator/denominator records, including empty
polynomials, constant terms, duplicate terms and repeated factors. -/
theorem evaluate_assigned {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (polynomial : SparsePolynomial X d) :
    evaluate (polynomial.terms.map (assignTerm assignment)) = polynomial.rawValue assignment := by
  unfold evaluate sumValues
  simpa only [List.map_map, Function.comp_def, termValue_assignTerm] using
    RawFractionFoldMachine.sparseRawValue_fold assignment polynomial

theorem nonzero_assigned_iff {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (polynomial : SparsePolynomial X d) :
    decide ((evaluate (polynomial.terms.map (assignTerm assignment))).numerator ≠ 0) = true ↔
      polynomial.value (fun x => (assignment x).value) ≠ 0 := by
  rw [evaluate_assigned, decide_eq_true_eq]
  rw [← SparsePolynomial.value_rawValue]
  exact not_congr (RationalCoefficient.value_eq_zero_iff _).symm

end AssignedPolynomialMachine

end ImpDichotomy.Complexity

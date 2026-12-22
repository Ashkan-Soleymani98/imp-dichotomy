import ImpDichotomy.Complexity.MachineFiniteData
import ImpDichotomy.Complexity.MachineIndexedPolynomial

/-!
# Uniform indexed evaluation over a fixed rationally labeled finite domain

Domain labels are fixed finite program data. The input assignment is an
arbitrary list of domain symbols, mapped by actual machines to signed
fractions before dynamic indexed evaluation. No assignment value is fixed as
a program parameter. External input decoding remains a separate obligation.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace LabeledPolynomialMachine

variable {D : Type} [Fintype D]

def valuesEncoding : FinEncoding (List D) := FoldMachine.listEncoding (singletonEncoding D)

def encoding : FinEncoding (List IndexedPolynomialMachine.IndexedTerm × List D) :=
  ProductMachine.encoding (FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding) valuesEncoding

def evaluate (label : D → RationalCoefficient)
    (pair : List IndexedPolynomialMachine.IndexedTerm × List D) : RationalCoefficient :=
  IndexedPolynomialMachine.evaluate (pair.1, pair.2.map label)

noncomputable def labelComputableInPolyTime (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (singletonEncoding D) RawFractionMachine.encoding label :=
  finiteInputFunctionComputableInPolyTime RawFractionMachine.encoding .separator label

noncomputable def valuesComputableInPolyTime (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (valuesEncoding (D := D)) IndexedPolynomialMachine.valuesEncoding (List.map label) :=
  encodedListMapComputableInPolyTime (singletonEncoding D) RawFractionMachine.encoding label
    (labelComputableInPolyTime label)

noncomputable def evaluateComputableInPolyTime (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (encoding (D := D)) RawFractionMachine.encoding (evaluate label) := by
  have ht := productFirstTotalComputableInPolyTime (FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding)
    (valuesEncoding (D := D))
  have hv := productSecondTotalComputableInPolyTime (FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding)
    (valuesEncoding (D := D))
  have hl := MachineComposition.comp hv (valuesComputableInPolyTime label)
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hl
  simpa only [Function.comp_def, evaluate] using
    MachineComposition.comp hpair IndexedPolynomialMachine.evaluateComputableInPolyTime

noncomputable def nonzeroComputableInPolyTime (label : D → RationalCoefficient) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool
      (fun pair => decide ((evaluate label pair).numerator ≠ 0)) :=
  MachineComposition.comp (evaluateComputableInPolyTime label) RawFractionZeroMachine.computableInPolyTime

@[simp] theorem lookupValue_labeled (label : D → RationalCoefficient) (values : List D) (i : Fin values.length) :
    IndexedPolynomialMachine.lookupValue (i.val, values.map label) = label (values.get i) := by
  simp only [IndexedPolynomialMachine.lookupValue, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some, List.get_eq_getElem]

theorem factorValues_prepared {d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (term : Term (Fin values.length) d) :
    IndexedPolynomialMachine.factorValues ((IndexedPolynomialMachine.prepareTerm term).2, values.map label) =
      term.factors.map (fun i => label (values.get i)) := by
  simp only [IndexedPolynomialMachine.factorValues, IndexedPolynomialMachine.prepareTerm,
    List.map_map, Function.comp_def, lookupValue_labeled]

@[simp] theorem termValue_prepared {d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (term : Term (Fin values.length) d) :
    IndexedPolynomialMachine.termValue (IndexedPolynomialMachine.prepareTerm term, values.map label) =
      term.rawValue (fun i => label (values.get i)) := by
  change term.coefficient.rawMul (rawMonomialValue id
    (IndexedPolynomialMachine.factorValues ((IndexedPolynomialMachine.prepareTerm term).2, values.map label))) = _
  rw [factorValues_prepared, AssignedPolynomialMachine.rawMonomialValue_id_map]
  rfl

theorem evaluate_prepared {d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (polynomial : SparsePolynomial (Fin values.length) d) :
    evaluate label (polynomial.terms.map IndexedPolynomialMachine.prepareTerm, values) =
      polynomial.rawValue (fun i => label (values.get i)) := by
  unfold evaluate IndexedPolynomialMachine.evaluate AssignedPolynomialMachine.sumValues
  simpa only [List.map_map, Function.comp_def, termValue_prepared] using
    RawFractionFoldMachine.sparseRawValue_fold (fun i => label (values.get i)) polynomial

theorem nonzero_prepared_iff {d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (polynomial : SparsePolynomial (Fin values.length) d) :
    decide ((evaluate label (polynomial.terms.map IndexedPolynomialMachine.prepareTerm, values)).numerator ≠ 0) = true ↔
      polynomial.value (fun i => (label (values.get i)).value) ≠ 0 := by
  rw [evaluate_prepared, decide_eq_true_eq, ← SparsePolynomial.value_rawValue]
  exact not_congr (RationalCoefficient.value_eq_zero_iff _).symm

theorem termValue_prepared_of_lookup {n d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (term : Term (Fin n) d) :
    IndexedPolynomialMachine.termValue (IndexedPolynomialMachine.prepareTerm term, values.map label) =
      term.rawValue (label ∘ assignment) := by
  have hfactor : IndexedPolynomialMachine.factorValues
      ((IndexedPolynomialMachine.prepareTerm term).2, values.map label) = term.factors.map (label ∘ assignment) := by
    simp only [IndexedPolynomialMachine.factorValues, IndexedPolynomialMachine.prepareTerm,
      List.map_map, Function.comp_def, IndexedPolynomialMachine.lookupValue, List.getElem?_map,
      hlookup, Option.map_some, Option.getD_some]
  change term.coefficient.rawMul (rawMonomialValue id
    (IndexedPolynomialMachine.factorValues ((IndexedPolynomialMachine.prepareTerm term).2, values.map label))) = _
  rw [hfactor, AssignedPolynomialMachine.rawMonomialValue_id_map]
  rfl

theorem evaluate_prepared_of_lookup {n d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (polynomial : SparsePolynomial (Fin n) d) :
    evaluate label (polynomial.terms.map IndexedPolynomialMachine.prepareTerm, values) =
      polynomial.rawValue (label ∘ assignment) := by
  unfold evaluate IndexedPolynomialMachine.evaluate AssignedPolynomialMachine.sumValues
  simpa only [List.map_map, Function.comp_def, termValue_prepared_of_lookup label values assignment hlookup] using
    RawFractionFoldMachine.sparseRawValue_fold (label ∘ assignment) polynomial

theorem nonzero_prepared_of_lookup {n d : ℕ} (label : D → RationalCoefficient) (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (polynomial : SparsePolynomial (Fin n) d) :
    decide ((evaluate label (polynomial.terms.map IndexedPolynomialMachine.prepareTerm, values)).numerator ≠ 0) = true ↔
      polynomial.value (fun i => (label (assignment i)).value) ≠ 0 := by
  rw [evaluate_prepared_of_lookup label values assignment hlookup, decide_eq_true_eq,
    ← SparsePolynomial.value_rawValue]
  exact not_congr (RationalCoefficient.value_eq_zero_iff _).symm

end LabeledPolynomialMachine

end ImpDichotomy.Complexity

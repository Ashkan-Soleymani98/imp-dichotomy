import ImpDichotomy.Complexity.MachineListIndex
import ImpDichotomy.Complexity.MachineOptionValue
import ImpDichotomy.Complexity.MachineAssignedPolynomial

/-!
# Uniform machine evaluation using an input assignment table

Factor occurrences are binary natural indices. The assignment is a delimited
input list of signed fractions. Actual dynamic lookup and context-preserving
list mapping supply every factor value, then the checked arithmetic machines
evaluate the term list. Invalid indices receive zero in this total arithmetic
routine; the exact agreement theorem uses the original bounded variable
indices. External decoding and CSP-certificate validation are still separate.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def productSwapComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea eb) (ProductMachine.encoding eb ea) Prod.swap := by
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productSecondTotalComputableInPolyTime ea eb) (productFirstTotalComputableInPolyTime ea eb)

namespace IndexedPolynomialMachine

abbrev IndexedTerm := RationalCoefficient × List ℕ

def valuesEncoding : FinEncoding (List RationalCoefficient) := FoldMachine.listEncoding RawFractionMachine.encoding

def termEncoding : FinEncoding IndexedTerm :=
  ProductMachine.encoding RawFractionMachine.encoding (FoldMachine.listEncoding finEncodingNatBool)

def encoding : FinEncoding (List IndexedTerm × List RationalCoefficient) :=
  ProductMachine.encoding (FoldMachine.listEncoding termEncoding) valuesEncoding

def lookupValue (pair : ℕ × List RationalCoefficient) : RationalCoefficient :=
  pair.2[pair.1]?.getD .rawZero

def factorValues (pair : List ℕ × List RationalCoefficient) : List RationalCoefficient :=
  pair.1.map (fun i => lookupValue (i, pair.2))

def termValue (pair : IndexedTerm × List RationalCoefficient) : RationalCoefficient :=
  pair.1.1.rawMul (rawMonomialValue id (factorValues (pair.1.2, pair.2)))

def evaluate (pair : List IndexedTerm × List RationalCoefficient) : RationalCoefficient :=
  AssignedPolynomialMachine.sumValues (pair.1.map (fun t => termValue (t, pair.2)))

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool valuesEncoding)
      RawFractionMachine.encoding lookupValue := by
  have hs := productSwapComputableInPolyTime finEncodingNatBool valuesEncoding
  have hi := MachineComposition.comp hs (ListIndexMachine.computableInPolyTime RawFractionMachine.encoding)
  simpa only [Function.comp_def, lookupValue] using
    MachineComposition.comp hi (optionGetDComputableInPolyTime RawFractionMachine.encoding .rawZero)

noncomputable def factorsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) valuesEncoding)
      valuesEncoding factorValues :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool RawFractionMachine.encoding
    valuesEncoding lookupValue lookupComputableInPolyTime

noncomputable def termComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding termEncoding valuesEncoding)
      RawFractionMachine.encoding termValue := by
  have ht := productFirstTotalComputableInPolyTime termEncoding valuesEncoding
  have hv := productSecondTotalComputableInPolyTime termEncoding valuesEncoding
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding
    (FoldMachine.listEncoding finEncodingNatBool))
  have hf := MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding
    (FoldMachine.listEncoding finEncodingNatBool))
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hv
  have hvalues := MachineComposition.comp harg factorsComputableInPolyTime
  have hp := MachineComposition.comp hvalues AssignedPolynomialMachine.productComputableInPolyTime
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hp
  simpa only [Function.comp_def, termValue] using
    MachineComposition.comp hpair RawFractionMachine.rawMulComputableInPolyTime

noncomputable def evaluateComputableInPolyTime :
    TM2ComputableInPolyTime encoding RawFractionMachine.encoding evaluate := by
  have hm := encodedListMapWithContextComputableInPolyTime termEncoding RawFractionMachine.encoding
    valuesEncoding termValue termComputableInPolyTime
  simpa only [Function.comp_def, evaluate] using
    MachineComposition.comp hm AssignedPolynomialMachine.sumComputableInPolyTime

noncomputable def nonzeroComputableInPolyTime :
    TM2ComputableInPolyTime encoding finEncodingBoolBool
      (fun pair => decide ((evaluate pair).numerator ≠ 0)) :=
  MachineComposition.comp evaluateComputableInPolyTime RawFractionZeroMachine.computableInPolyTime

def prepareTerm {n d : ℕ} (term : Term (Fin n) d) : IndexedTerm :=
  (term.coefficient, term.factors.map Fin.val)

@[simp] theorem lookupValue_fin (values : List RationalCoefficient) (i : Fin values.length) :
    lookupValue (i.val, values) = values.get i := by
  simp only [lookupValue, List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]

theorem factorValues_prepareTerm {d : ℕ} (values : List RationalCoefficient)
    (term : Term (Fin values.length) d) :
    factorValues ((prepareTerm term).2, values) = term.factors.map values.get := by
  simp only [factorValues, prepareTerm, List.map_map, Function.comp_def, lookupValue_fin]

@[simp] theorem termValue_prepareTerm {d : ℕ} (values : List RationalCoefficient)
    (term : Term (Fin values.length) d) :
    termValue (prepareTerm term, values) = term.rawValue values.get := by
  change term.coefficient.rawMul (rawMonomialValue id (factorValues ((prepareTerm term).2, values))) = _
  rw [factorValues_prepareTerm, AssignedPolynomialMachine.rawMonomialValue_id_map]
  rfl

/-- Exact agreement with the original raw verifier evaluation for its genuine
bounded indices, including zero variables, nullary terms and repeated factors. -/
theorem evaluate_prepared {d : ℕ} (values : List RationalCoefficient)
    (polynomial : SparsePolynomial (Fin values.length) d) :
    evaluate (polynomial.terms.map prepareTerm, values) = polynomial.rawValue values.get := by
  unfold evaluate AssignedPolynomialMachine.sumValues
  simpa only [List.map_map, Function.comp_def, termValue_prepareTerm] using
    RawFractionFoldMachine.sparseRawValue_fold values.get polynomial

theorem nonzero_prepared_iff {d : ℕ} (values : List RationalCoefficient)
    (polynomial : SparsePolynomial (Fin values.length) d) :
    decide ((evaluate (polynomial.terms.map prepareTerm, values)).numerator ≠ 0) = true ↔
      polynomial.value (fun i => (values.get i).value) ≠ 0 := by
  rw [evaluate_prepared, decide_eq_true_eq, ← SparsePolynomial.value_rawValue]
  exact not_congr (RationalCoefficient.value_eq_zero_iff _).symm

end IndexedPolynomialMachine

end ImpDichotomy.Complexity

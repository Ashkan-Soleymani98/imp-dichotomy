import ImpDichotomy.Complexity.MachineFiniteNumericalMatrix
import ImpDichotomy.Complexity.MachineCoefficientPolynomial

/-! # Actual finite-array evaluation vectors in the binomial monomial order -/

namespace ImpDichotomy.Complexity.AssignmentEvaluationMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra

variable {D : Type} [Fintype D] {n d : ℕ}

def encoding : FinEncoding (List Unit × List D) :=
  ProductMachine.encoding UnitVectorMachine.columnsEncoding LabeledPolynomialMachine.valuesEncoding

def entry (label : D → ℚ) (pair : List ℕ × List D) : RationalCoefficient :=
  NormalizedFractionMachine.normalize (LabeledPolynomialMachine.evaluate (fun a => RationalCoefficient.ofRat (label a))
    (FiniteNumericalMatrixMachine.terms pair.1, pair.2))

noncomputable def entryComputableInPolyTime (label : D → ℚ) :
    TM2ComputableInPolyTime (ProductMachine.encoding MonomialCodeMachine.wordEncoding LabeledPolynomialMachine.valuesEncoding)
      RawFractionMachine.encoding (entry label) := by
  have hw := MachineComposition.comp (productFirstTotalComputableInPolyTime MonomialCodeMachine.wordEncoding
    (LabeledPolynomialMachine.valuesEncoding (D := D))) FiniteNumericalMatrixMachine.termsComputableInPolyTime
  have ha := productSecondTotalComputableInPolyTime MonomialCodeMachine.wordEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw ha)
    (LabeledPolynomialMachine.evaluateComputableInPolyTime (fun a => RationalCoefficient.ofRat (label a)))
  exact MachineComposition.comp he NormalizedFractionMachine.computableInPolyTime

def evaluate (label : D → ℚ) (d : ℕ) (pair : List Unit × List D) : List RationalCoefficient :=
  (MonomialCodeMachine.codes d pair.1).map (fun word => entry label (word, pair.2))

noncomputable def computableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D)) RationalRowMachine.encoding (evaluate label d) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding
    (LabeledPolynomialMachine.valuesEncoding (D := D))) (MonomialCodeMachine.computableInPolyTime d)
  have ha := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd ha)
    (encodedListMapWithContextComputableInPolyTime MonomialCodeMachine.wordEncoding RawFractionMachine.encoding
      LabeledPolynomialMachine.valuesEncoding (entry label) (entryComputableInPolyTime label))

theorem entry_monomial (label : D → ℚ) (φ : Fin n → D) (α : BoundedMonomial (Fin n) d) :
    entry label (monomialData α, List.ofFn φ) = RationalCoefficient.ofRat (evaluationVector d label φ α) := by
  unfold entry
  have ht : FiniteNumericalMatrixMachine.terms (monomialData α) =
      (monomialQuery α).terms.map IndexedPolynomialMachine.prepareTerm := rfl
  rw [ht, LabeledPolynomialMachine.evaluate_prepared_of_lookup
    (fun a => RationalCoefficient.ofRat (label a)) (List.ofFn φ) φ (by intro i; simp)]
  unfold NormalizedFractionMachine.normalize
  rw [SparsePolynomial.value_rawValue]
  simp only [Function.comp_apply, RationalCoefficient.value_ofRat]
  exact congrArg RationalCoefficient.ofRat (monomialQuery_value α label φ)

theorem evaluate_ofFn (label : D → ℚ) (φ : Fin n → D) :
    evaluate label d (List.replicate n (), List.ofFn φ) =
      RationalRowMachine.canonicalRow (finiteMonomialEvaluation d label φ) := by
  rw [evaluate, CoefficientPolynomialMachine.codes_ofFn]
  simp only [List.map_ofFn, RationalRowMachine.canonicalRow]
  apply congrArg List.ofFn
  funext i
  exact entry_monomial label φ ((finiteMonomialIndex n d).symm i)

end ImpDichotomy.Complexity.AssignmentEvaluationMachine

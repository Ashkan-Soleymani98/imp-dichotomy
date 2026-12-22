import ImpDichotomy.Algorithm.FiniteNumericalCoordinates
import ImpDichotomy.LinearAlgebra.KernelBasis

/-! # Evaluation and ideal coefficient bases from an indicator basis -/

namespace ImpDichotomy.Algorithm

open Complexity Reconstruction LinearAlgebra

variable {D : Type} {n k d : ℕ}

theorem rowSpan_map_linear {a b : ℕ} (f : Row a →ₗ[ℚ] Row b) (rows : List (Row a)) :
    rowSpan (rows.map f) = (rowSpan rows).map f := by
  rw [rowSpan, rowSpan, Submodule.map_span]
  apply congrArg (Submodule.span ℚ)
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_map]

def numericalImageRows (domain : D ≃ Fin k) (label : D → ℚ)
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length)) :
    List (Row (finiteMonomials n d).length) :=
  bs.map (fun b => finiteMonomialMap domain label b.row)

theorem numericalImageRows_span [Fintype D] (domain : D ≃ Fin k) (label : D → ℚ)
    (R : Set (Fin n → D))
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length))
    (hbs : pivotSpan bs = (indicatorSpan d R).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap) :
    rowSpan (numericalImageRows domain label bs) =
      (numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap := by
  have hmap := rowSpan_map_linear (finiteMonomialMap domain label) (pivotRows bs)
  simp only [pivotRows, List.map_map, Function.comp_def] at hmap
  rw [numericalImageRows, hmap]
  change (pivotSpan bs).map (finiteMonomialMap domain label) = _
  rw [hbs, finiteMonomialMap_span]

def finiteEvaluationBasis (domain : D ≃ Fin k) (label : D → ℚ)
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length)) :
    List (PivotRow (finiteMonomials n d).length) := rowReduce (numericalImageRows domain label bs)

theorem finiteEvaluationBasis_span [Fintype D] (domain : D ≃ Fin k) (label : D → ℚ)
    (R : Set (Fin n → D))
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length))
    (hbs : pivotSpan bs = (indicatorSpan d R).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap) :
    pivotSpan (finiteEvaluationBasis domain label bs) =
      (numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap := by
  rw [finiteEvaluationBasis, rowReduce_span, numericalImageRows_span domain label R bs hbs]

theorem finiteEvaluationBasis_length (domain : D ≃ Fin k) (label : D → ℚ)
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length)) :
    (finiteEvaluationBasis domain label bs).length ≤ (n+d).choose d := by
  simpa only [← finiteMonomials_length] using echelon_length_le (rowReduce_echelon (numericalImageRows domain label bs))

def finiteIdealCoefficientBasis (domain : D ≃ Fin k) (label : D → ℚ)
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length)) :
    List (PivotRow (finiteMonomials n d).length) := kernelBasis (numericalImageRows domain label bs)

theorem finiteIdealCoefficientBasis_span [Fintype D] (domain : D ≃ Fin k) (label : D → ℚ)
    (R : Set (Fin n → D))
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length))
    (hbs : pivotSpan bs = (indicatorSpan d R).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap) :
    pivotSpan (finiteIdealCoefficientBasis domain label bs) =
      (rowDotForm (finiteMonomials n d).length).orthogonal
        ((numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap) := by
  rw [finiteIdealCoefficientBasis, kernelBasis_span]
  change (rowDotForm _).orthogonal (rowSpan (numericalImageRows domain label bs)) = _
  rw [numericalImageRows_span domain label R bs hbs]

def coefficientQuery (q : Row (finiteMonomials n d).length) : SparsePolynomial (Fin n) d :=
  ⟨List.ofFn (fun i => { monomialTerm ((finiteMonomialIndex n d).symm i) with
    coefficient := RationalCoefficient.ofRat (q i) })⟩

theorem coefficientQuery_value (q : Row (finiteMonomials n d).length) (label : D → ℚ) (φ : Fin n → D) :
    (coefficientQuery q).value (label ∘ φ) = rowDot q (finiteMonomialEvaluation d label φ) := by
  unfold coefficientQuery SparsePolynomial.value
  rw [List.map_ofFn, List.sum_ofFn]
  change (∑ i : Fin (finiteMonomials n d).length,
    (RationalCoefficient.ofRat (q i)).value *
      monomialValue (label ∘ φ) (monomialTerm ((finiteMonomialIndex n d).symm i)).factors) =
    ∑ i : Fin (finiteMonomials n d).length, q i * evaluationVector d label φ ((finiteMonomialIndex n d).symm i)
  simp only [RationalCoefficient.value_ofRat]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hm := monomialTerm_value ((finiteMonomialIndex n d).symm i) label φ
  simpa only [Term.value, monomialTerm, RationalCoefficient.value_ofRat, one_mul] using hm

theorem mem_idealCoefficientSpace_iff [Fintype D] (label : D → ℚ) (R : Set (Fin n → D))
    (q : Row (finiteMonomials n d).length) :
    q ∈ (rowDotForm (finiteMonomials n d).length).orthogonal
      ((numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap) ↔
      ∀ φ ∈ R, (coefficientQuery q).value (label ∘ φ) = 0 := by
  rw [Submodule.comap_equiv_eq_map_symm, numericalSpan, Submodule.map_span]
  simp only [Set.image_image]
  constructor
  · intro h φ hφ
    rw [coefficientQuery_value, rowDot_comm]
    exact h _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)
  · intro h
    change Submodule.span ℚ _ ≤ LinearMap.ker ((rowDotForm _).flip q)
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    change rowDot _ q = 0
    rw [rowDot_comm]
    have heq : (finiteNumericalCoordinatesEquiv n d).symm (evaluationVector d label φ) = finiteMonomialEvaluation d label φ := by
      apply (finiteNumericalCoordinatesEquiv n d).injective
      rw [LinearEquiv.apply_symm_apply, coordinates_finiteMonomialEvaluation]
    change rowDot q ((finiteNumericalCoordinatesEquiv n d).symm (evaluationVector d label φ)) = 0
    rw [heq, ← coefficientQuery_value]
    exact h φ hφ

end ImpDichotomy.Algorithm

import ImpDichotomy.Algorithm.FiniteMonomialIndices
import ImpDichotomy.Algorithm.FiniteTaylorMembership

/-! # Numerical coordinates in the actual bounded-monomial enumeration

Unit sparse monomials give the exact numerical image of the indicator span.
The coordinate order is the checked tuple/sort/dedup enumeration, whose length
is binomial. This avoids an opaque finite enumeration in output algorithms.
-/

namespace ImpDichotomy.Algorithm

open Complexity Reconstruction LinearAlgebra

variable {D : Type} {n k d : ℕ}

def finiteNumericalCoordinatesEquiv (n d : ℕ) :
    Row (finiteMonomials n d).length ≃ₗ[ℚ] (BoundedMonomial (Fin n) d → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (finiteMonomialIndex n d)

def monomialTerm (α : BoundedMonomial (Fin n) d) : Term (Fin n) d where
  coefficient := RationalCoefficient.ofRat 1
  factors := α.val.toMultiset.sort (· ≤ ·)
  degree_le := by
    simpa only [Multiset.length_sort, Finsupp.card_toMultiset] using α.property

def monomialQuery (α : BoundedMonomial (Fin n) d) : SparsePolynomial (Fin n) d :=
  ⟨[monomialTerm α]⟩

theorem monomialTerm_value (α : BoundedMonomial (Fin n) d) (label : D → ℚ) (φ : Fin n → D) :
    (monomialTerm α).value (label ∘ φ) = evaluationVector d label φ α := by
  simp only [Term.value, monomialTerm, RationalCoefficient.value_ofRat, one_mul,
    monomialValue_eq_prod]
  rw [listExponent_evaluation, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
  rfl

theorem monomialQuery_value (α : BoundedMonomial (Fin n) d) (label : D → ℚ) (φ : Fin n → D) :
    (monomialQuery α).value (label ∘ φ) = evaluationVector d label φ α := by
  simpa only [monomialQuery, SparsePolynomial.value, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using monomialTerm_value α label φ

noncomputable def finiteMonomialEvaluation (d : ℕ) (label : D → ℚ) (φ : Fin n → D) :
    Row (finiteMonomials n d).length :=
  fun i => evaluationVector d label φ ((finiteMonomialIndex n d).symm i)

@[simp] theorem coordinates_finiteMonomialEvaluation (label : D → ℚ) (φ : Fin n → D) :
    finiteNumericalCoordinatesEquiv n d (finiteMonomialEvaluation d label φ) =
      evaluationVector d label φ := by
  funext α
  change evaluationVector d label φ ((finiteMonomialIndex n d).symm (finiteMonomialIndex n d α)) = _
  rw [Equiv.symm_apply_apply]

def finiteMonomialMap (domain : D ≃ Fin k) (label : D → ℚ) :
    Row (finiteIndicatorCoordinates (n := n) domain d).length →ₗ[ℚ] Row (finiteMonomials n d).length :=
  LinearMap.pi (fun i => (sparseIndicatorFunctional domain label
    (monomialQuery ((finiteMonomialIndex n d).symm i))).comp
      (finiteIndicatorCoordinatesEquiv domain d).toLinearMap)

theorem finiteMonomialMap_indicator (domain : D ≃ Fin k) (label : D → ℚ) (φ : Fin n → D) :
    finiteMonomialMap domain label ((finiteIndicatorCoordinatesEquiv domain d).symm (indicator d φ)) =
      finiteMonomialEvaluation d label φ := by
  funext i
  change sparseIndicatorFunctional domain label (monomialQuery ((finiteMonomialIndex n d).symm i))
    (finiteIndicatorCoordinatesEquiv domain d ((finiteIndicatorCoordinatesEquiv domain d).symm (indicator d φ))) = _
  rw [LinearEquiv.apply_symm_apply, sparseIndicatorFunctional_indicator, monomialQuery_value]
  rfl

def finiteMonomialRows (domain : D ≃ Fin k) (label : D → ℚ) :
    List (Row (finiteIndicatorCoordinates (n := n) domain d).length) :=
  (finiteMonomials n d).map (fun α => finiteSparseQueryRow domain label (monomialQuery α))

theorem finiteMonomialRows_ofFn (domain : D ≃ Fin k) (label : D → ℚ) :
    finiteMonomialRows domain label = List.ofFn (fun i : Fin (finiteMonomials n d).length =>
      finiteSparseQueryRow domain label (monomialQuery ((finiteMonomialIndex n d).symm i))) := by
  change (finiteMonomials n d).map (fun α => finiteSparseQueryRow domain label (monomialQuery α)) =
    List.ofFn (fun i : Fin (finiteMonomials n d).length =>
      finiteSparseQueryRow domain label (monomialQuery ((finiteMonomials n d).get i)))
  simpa only [List.get_eq_getElem] using (List.ofFn_getElem_eq_map (finiteMonomials n d)
    (fun α => finiteSparseQueryRow domain label (monomialQuery α))).symm

theorem finiteMonomialRows_mulVec (domain : D ≃ Fin k) (label : D → ℚ)
    (v : Row (finiteIndicatorCoordinates (n := n) domain d).length) :
    Matrix.mulVec (fun i : Fin (finiteMonomials n d).length =>
      finiteSparseQueryRow domain label (monomialQuery ((finiteMonomialIndex n d).symm i))) v =
        finiteMonomialMap domain label v := by
  funext i
  exact rowDot_finiteSparseQueryRow domain label _ v

theorem finiteMonomialMap_span [Fintype D] (domain : D ≃ Fin k) (label : D → ℚ)
    (R : Set (Fin n → D)) :
    ((indicatorSpan d R).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap).map
      (finiteMonomialMap domain label) =
        (numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap := by
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm,
    indicatorSpan, numericalSpan, Submodule.map_span, Submodule.map_span, Submodule.map_span,
    Set.image_image, Set.image_image]
  simp only [Set.image_image]
  apply congrArg (Submodule.span ℚ)
  apply Set.image_congr
  intro φ _
  change finiteMonomialMap domain label ((finiteIndicatorCoordinatesEquiv domain d).symm (indicator d φ)) =
    (finiteNumericalCoordinatesEquiv n d).symm (evaluationVector d label φ)
  rw [finiteMonomialMap_indicator]
  apply (finiteNumericalCoordinatesEquiv n d).injective
  rw [coordinates_finiteMonomialEvaluation, LinearEquiv.apply_symm_apply]

end ImpDichotomy.Algorithm

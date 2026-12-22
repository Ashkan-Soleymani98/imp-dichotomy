import ImpDichotomy.Reconstruction.Local
import ImpDichotomy.FiniteMonomials

/-!
# Recovering numerical evaluations from indicator coordinates

The internal indicator degree counts support size. Numerical monomials retain
their original total degree: no interpolation or degree-increasing substitution
is used in this map.
-/

namespace ImpDichotomy.Reconstruction

open scoped BigOperators

variable {X D : Type} [Fintype X] [Fintype D]

omit [Fintype X] in
theorem boundedMonomial_support_card_le {d : ℕ} (α : BoundedMonomial X d) :
    α.val.support.card ≤ d := by
  classical
  calc
    α.val.support.card = ∑ x ∈ α.val.support, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ α.val.support, α.val x := Finset.sum_le_sum
      (fun x hx => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    _ ≤ d := α.property

noncomputable def monomialSupport {d : ℕ} (α : BoundedMonomial X d) :
    SmallSupport X d := ⟨α.val.support, boundedMonomial_support_card_le α⟩

noncomputable def numericalMap (d : ℕ) (label : D → ℚ) :
    IndicatorSpace X D d →ₗ[ℚ] (BoundedMonomial X d → ℚ) := by
  classical
  exact LinearMap.pi (fun α : BoundedMonomial X d => ∑ a : (monomialSupport α).val → D,
    (∏ x : (monomialSupport α).val, label (a x) ^ α.val x.val) •
      ((LinearMap.proj a : IndicatorBlock D (monomialSupport α) →ₗ[ℚ] ℚ).comp
        (LinearMap.proj (monomialSupport α) :
          IndicatorSpace X D d →ₗ[ℚ] IndicatorBlock D (monomialSupport α))))

omit [Fintype X] in
theorem numericalMap_indicator (d : ℕ) (label : D → ℚ) (φ : X → D) :
    numericalMap d label (indicator d φ) = evaluationVector d label φ := by
  classical
  funext α
  simp only [numericalMap, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    indicator, smul_eq_mul]
  rw [Fintype.sum_eq_single (fun x : (monomialSupport α).val => φ x.val)]
  · simp only [Pi.single_eq_same, mul_one]
    exact Finset.prod_coe_sort α.val.support (fun x => label (φ x) ^ α.val x)
  · intro a ha
    simp [ha]

noncomputable def numericalSpan (d : ℕ) (label : D → ℚ) (R : Set (X → D)) :
    Submodule ℚ (BoundedMonomial X d → ℚ) :=
  Submodule.span ℚ (evaluationVector d label '' R)

omit [Fintype X] in
/-- Equation (3.2): the numerical evaluation space is the image of the indicator span. -/
theorem numericalSpan_eq_map (d : ℕ) (label : D → ℚ) (R : Set (X → D)) :
    numericalSpan d label R = (indicatorSpan d R).map (numericalMap d label) := by
  rw [indicatorSpan, Submodule.map_span, Set.image_image]
  change Submodule.span ℚ (evaluationVector d label '' R) =
    Submodule.span ℚ ((fun φ => numericalMap d label (indicator d φ)) '' R)
  simp_rw [numericalMap_indicator]

omit [Fintype X] in
theorem numericalSpan_eq_of_indicatorSpan_eq
    (d : ℕ) (label : D → ℚ) (R R' : Set (X → D))
    (h : indicatorSpan d R = indicatorSpan d R') :
    numericalSpan d label R = numericalSpan d label R' := by
  rw [numericalSpan_eq_map, numericalSpan_eq_map, h]

end ImpDichotomy.Reconstruction

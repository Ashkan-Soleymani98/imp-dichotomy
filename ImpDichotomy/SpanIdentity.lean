import ImpDichotomy.SpanCriterion
import ImpDichotomy.PolynomialLifting

/-!
# From the finite span condition to polynomial evaluation identities

The canonical evaluation-vector equality supplies a weighted identity for every
bounded-degree polynomial. Membership in the covered evaluation span supplies
the weights, indexed by the finite subtype of covered endomorphisms.
-/

namespace ImpDichotomy

open scoped BigOperators

section WeightedIdentity

variable {D E : Type} [Fintype E]

/-- Weighted reconstruction of all bounded monomials reconstructs every
polynomial of the same total-degree bound. -/
theorem weighted_evaluation_vectors_give_canonical_identity
    (d : ℕ) (label : D → ℚ) (maps : E → D → D) (weights : E → ℚ)
    (hv : evaluationVector d label id =
      ∑ i : E, weights i • evaluationVector d label (maps i)) :
    CanonicalEvaluationIdentity d label maps weights := by
  classical
  intro q hq
  have hmonomial (α : D →₀ ℕ) (hα : α.sum (fun _ k => k) ≤ d) :
      α.prod (fun a k => label a ^ k) =
        ∑ i : E, weights i * α.prod (fun a k => label (maps i a) ^ k) := by
    have h := congrFun hv ⟨α, hα⟩
    simpa [evaluationVector] using h
  calc
    MvPolynomial.eval label q =
        ∑ α ∈ q.support, q.coeff α * α.prod (fun a k => label a ^ k) := by
      rfl
    _ = ∑ α ∈ q.support,
        ∑ i : E, weights i *
          (q.coeff α * α.prod (fun a k => label (maps i a) ^ k)) := by
      apply Finset.sum_congr rfl
      intro α hα
      rw [hmonomial α ((MvPolynomial.le_totalDegree hα).trans hq), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∑ i : E, weights i * MvPolynomial.eval (label ∘ maps i) q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      change (∑ α ∈ q.support, weights i *
        (q.coeff α * α.prod (fun a k => label (maps i a) ^ k))) =
          weights i * ∑ α ∈ q.support,
            q.coeff α * α.prod (fun a k => label (maps i a) ^ k)
      exact (Finset.mul_sum _ _ _).symm

end WeightedIdentity

section SpanCondition

variable {D : Type} [Fintype D]

/-- The finite indexing type of endomorphisms having a Taylor cover. -/
abbrev CoveredEndomorphism (Γ : Language D) :=
  {e : endomorphisms Γ // Covered Γ e}

noncomputable instance (Γ : Language D) : Fintype (CoveredEndomorphism Γ) := by
  classical
  exact Fintype.ofFinite _

/-- The span condition supplies a single family of rational coefficients that
works for every canonical polynomial of total degree at most `d`. -/
theorem spanCondition_gives_canonical_identity
    (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) :
    ∃ weights : CoveredEndomorphism Γ → ℚ,
      CanonicalEvaluationIdentity d label
        (fun e : CoveredEndomorphism Γ => e.val.val) weights := by
  classical
  have hset :
      {v | ∃ e : endomorphisms Γ, Covered Γ e ∧ evaluationVector d label e.val = v} =
        Set.range (fun e : CoveredEndomorphism Γ => evaluationVector d label e.val.val) := by
    ext v
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e.val, e.property, rfl⟩
  have hs : evaluationVector d label id ∈ Submodule.span ℚ
      {v | ∃ e : endomorphisms Γ, Covered Γ e ∧ evaluationVector d label e.val = v} :=
    hspan
  rw [hset] at hs
  obtain ⟨weights, hweights⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hs
  exact ⟨weights, weighted_evaluation_vectors_give_canonical_identity
    d label (fun e : CoveredEndomorphism Γ => e.val.val) weights hweights.symm⟩

end SpanCondition

end ImpDichotomy

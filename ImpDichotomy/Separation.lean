import ImpDichotomy.SpanIdentity
import ImpDichotomy.FiniteMonomials

/-!
# A bounded-degree separating polynomial

Failure of the finite span condition gives a rational polynomial of the same
degree bound that vanishes on all covered endomorphisms and has value one at
the identity. This is the linear-separation input to the hardness reduction.
-/

namespace ImpDichotomy

open scoped BigOperators

/-- A linear functional on a finite coordinate space is given by its values
on the standard basis vectors. -/
theorem linearFunctional_eq_sum {I : Type} [Fintype I] [DecidableEq I]
    (ℓ : (I → ℚ) →ₗ[ℚ] ℚ) (v : I → ℚ) :
    ℓ v = ∑ i : I, ℓ (Pi.single i 1) * v i := by
  classical
  have hdecomp : (∑ i : I, Pi.single i (v i)) = v := by
    ext j
    simp
  calc
    ℓ v = ℓ (∑ i : I, Pi.single i (v i)) := by rw [hdecomp]
    _ = ∑ i : I, ℓ (Pi.single i (v i)) := by rw [map_sum]
    _ = ∑ i : I, ℓ (Pi.single i 1) * v i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hs : Pi.single i (v i) = v i • (Pi.single i (1 : ℚ) : I → ℚ) := by
        ext j
        by_cases hji : j = i
        · subst j
          simp
        · simp [hji]
      rw [hs, map_smul]
      exact mul_comm _ _

/-- Interpret the standard-coordinate coefficients of a linear functional as
coefficients of bounded-degree monomials. -/
noncomputable def polynomialOfFunctional {X : Type} [Fintype X] (d : ℕ)
    (ℓ : (BoundedMonomial X d → ℚ) →ₗ[ℚ] ℚ) : MvPolynomial X ℚ := by
  classical
  exact ∑ α : BoundedMonomial X d,
    MvPolynomial.monomial α.val (ℓ (Pi.single α 1))

theorem polynomialOfFunctional_totalDegree_le {X : Type} [Fintype X]
    (d : ℕ) (ℓ : (BoundedMonomial X d → ℚ) →ₗ[ℚ] ℚ) :
    (polynomialOfFunctional d ℓ).totalDegree ≤ d := by
  classical
  unfold polynomialOfFunctional
  apply MvPolynomial.totalDegree_finsetSum_le
  intro α hα
  exact (MvPolynomial.totalDegree_monomial_le α.val _).trans α.property

theorem polynomialOfFunctional_eval {X D : Type} [Fintype X]
    (d : ℕ) (ℓ : (BoundedMonomial X d → ℚ) →ₗ[ℚ] ℚ)
    (label : D → ℚ) (φ : X → D) :
    MvPolynomial.eval (label ∘ φ) (polynomialOfFunctional d ℓ) =
      ℓ (evaluationVector d label φ) := by
  classical
  unfold polynomialOfFunctional
  rw [map_sum]
  simp only [MvPolynomial.eval_monomial]
  exact (linearFunctional_eq_sum ℓ (evaluationVector d label φ)).symm

/-- The normalized separating polynomial used at the start of the hardness
argument. Its degree is at most `d`, it is one at the identity assignment, and
it vanishes at every covered endomorphism. No complexity assertion is made. -/
theorem not_spanCondition_gives_separating_polynomial
    {D : Type} [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hspan : ¬ SpanCondition Γ d label) :
    ∃ F : MvPolynomial D ℚ, F.totalDegree ≤ d ∧
      MvPolynomial.eval label F = 1 ∧
      ∀ e : CoveredEndomorphism Γ,
        MvPolynomial.eval (label ∘ e.val.val) F = 0 := by
  classical
  obtain ⟨ℓ, hzero, hid⟩ := LinearMap.exists_extend_of_notMem
    (0 : coveredEvaluationSpace Γ d label →ₗ[ℚ] ℚ) hspan 1
  refine ⟨polynomialOfFunctional d ℓ,
    polynomialOfFunctional_totalDegree_le d ℓ, ?_, ?_⟩
  · simpa using (polynomialOfFunctional_eval d ℓ label (id : D → D)).trans hid
  · intro e
    rw [polynomialOfFunctional_eval]
    have he : evaluationVector d label e.val.val ∈ coveredEvaluationSpace Γ d label :=
      Submodule.subset_span ⟨e.val, e.property, rfl⟩
    have hz := congrArg
      (fun f : coveredEvaluationSpace Γ d label →ₗ[ℚ] ℚ =>
        f ⟨evaluationVector d label e.val.val, he⟩) hzero
    simpa using hz

end ImpDichotomy

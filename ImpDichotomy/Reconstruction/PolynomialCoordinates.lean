import ImpDichotomy.Reconstruction.Numerical

/-! # Polynomial evaluation is a linear functional on bounded monomial coordinates -/

namespace ImpDichotomy.Reconstruction

open scoped Classical BigOperators

variable {X D : Type} [Fintype X] [Fintype D]

noncomputable def polynomialFunctional (d : ℕ) (q : MvPolynomial X ℚ) (hq : q.totalDegree≤d) :
    (BoundedMonomial X d → ℚ) →ₗ[ℚ] ℚ :=
  ∑ α : q.support,q.coeff α.val • LinearMap.proj ⟨α.val,(MvPolynomial.le_totalDegree α.property).trans hq⟩

theorem polynomialFunctional_evaluation (d : ℕ) (q : MvPolynomial X ℚ) (hq : q.totalDegree≤d)
    (label : D → ℚ) (φ : X → D) :
    polynomialFunctional d q hq (evaluationVector d label φ)=MvPolynomial.eval (label ∘ φ) q := by
  simp only [polynomialFunctional,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,evaluationVector]
  change (∑ α : q.support,q.coeff α.val*α.val.prod (fun x k => label (φ x)^k))=
    ∑ α∈q.support,q.coeff α*α.prod (fun x k => label (φ x)^k)
  exact Finset.sum_coe_sort q.support (fun α => q.coeff α*α.prod (fun x k => label (φ x)^k))

theorem numericalSpan_le_polynomial_ker (d : ℕ) (q : MvPolynomial X ℚ) (hq : q.totalDegree≤d)
    (label : D → ℚ) (R : Set (X → D))
    (hzero : ∀ φ∈R,MvPolynomial.eval (label ∘ φ) q=0) :
    numericalSpan d label R≤LinearMap.ker (polynomialFunctional d q hq) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨φ,hφ,rfl⟩
  change polynomialFunctional d q hq (evaluationVector d label φ)=0
  rw [polynomialFunctional_evaluation]
  exact hzero φ hφ

end ImpDichotomy.Reconstruction

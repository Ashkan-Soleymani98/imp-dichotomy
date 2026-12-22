import ImpDichotomy.Reconstruction.TaylorCoverSpan

/-! # Proposition 5.2 for the particular chosen covering domains

The weighted identity uses the original labels and the same coefficients
on every variable set. Each domain below is the domain actually chosen
for its covered endomorphism; the supremum is their finite subspace sum.
The algebraic equality only needs image containment. Requiring that the
chosen domains are Taylor is needed for the separate algorithmic step.
-/

namespace ImpDichotomy.Reconstruction

open scoped BigOperators

variable {D X : Type} [Fintype D] {Γ : Language D}

theorem numericalSpan_eq_iSup_chosen_cover_domains (d : ℕ) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) (P : Instance Γ X)
    (domains : CoveredEndomorphism Γ → Finset D)
    (hcover : ∀ e : CoveredEndomorphism Γ,∀ a : D,e.val.val a∈domains e) :
    numericalSpan d label P.Solutions =
      ⨆ e : CoveredEndomorphism Γ,numericalSpan d label (solutionsInSubdomain P (domains e)) := by
  classical
  obtain ⟨weights,hidentity⟩ := spanCondition_gives_evaluationVector_identity (X:=X) Γ d label hspan
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨φ,hφ,rfl⟩
    rw [hidentity φ]
    apply Submodule.sum_mem
    intro e _
    apply Submodule.smul_mem
    apply (le_iSup (fun e : CoveredEndomorphism Γ =>
      numericalSpan d label (solutionsInSubdomain P (domains e))) e)
    exact Submodule.subset_span ⟨e.val.val ∘ φ,
      ⟨endomorphism_maps_solution e.val P hφ,fun x => hcover e (φ x)⟩,rfl⟩
  · apply iSup_le
    intro e
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,hφ,rfl⟩
    exact Submodule.subset_span ⟨φ,hφ.1,rfl⟩

theorem vanishing_iff_chosen_cover_domains (d : ℕ) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) (P : Instance Γ X)
    (domains : CoveredEndomorphism Γ → Finset D)
    (hcover : ∀ e : CoveredEndomorphism Γ,∀ a : D,e.val.val a∈domains e)
    (f : MvPolynomial X ℚ) (hf : f.totalDegree≤d) :
    (∀ φ∈P.Solutions,MvPolynomial.eval (label ∘ φ) f=0) ↔
      ∀ e : CoveredEndomorphism Γ,∀ φ∈solutionsInSubdomain P (domains e),
        MvPolynomial.eval (label ∘ φ) f=0 := by
  classical
  constructor
  · intro h e φ hφ
    exact h φ hφ.1
  · intro h φ hφ
    obtain ⟨weights,hcanonical⟩ := spanCondition_gives_canonical_identity Γ d label hspan
    rw [canonical_evaluation_identity_lifts d label (fun e : CoveredEndomorphism Γ => e.val.val)
      weights hcanonical φ f hf]
    apply Finset.sum_eq_zero
    intro e _
    rw [h e (e.val.val ∘ φ)
      ⟨endomorphism_maps_solution e.val P hφ,fun x => hcover e (φ x)⟩,mul_zero]

end ImpDichotomy.Reconstruction

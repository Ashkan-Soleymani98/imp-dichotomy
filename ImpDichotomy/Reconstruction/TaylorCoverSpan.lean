import ImpDichotomy.Restriction
import ImpDichotomy.Reconstruction.Numerical

/-!
# Evaluation-space decomposition over actual Taylor covers

The actual finite-span condition gives one weighted evaluation-vector identity
valid for every assignment. A covered endomorphism sends each solution into its
Taylor cover, which may be strictly larger than the endomorphism's image. This
decomposes the complete numerical solution span into its Taylor-subdomain spans.
No idempotence of the covered endomorphisms or complexity bound is assumed.
-/

namespace ImpDichotomy

open scoped BigOperators

/-- Lifting a canonical polynomial identity also lifts the entire bounded-degree
evaluation vector, coordinate by coordinate on bounded monomials. -/
theorem canonical_evaluation_identity_lifts_vectors {D E X : Type} [Fintype E]
    (d : ℕ) (label : D → ℚ) (maps : E → D → D) (weights : E → ℚ)
    (hcanonical : CanonicalEvaluationIdentity d label maps weights) (φ : X → D) :
    evaluationVector d label φ =
      ∑ e : E, weights e • evaluationVector d label (maps e ∘ φ) := by
  classical
  funext α
  have hdegree : (MvPolynomial.monomial α.val (1 : ℚ)).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_monomial_le α.val _).trans α.property
  have h := canonical_evaluation_identity_lifts d label maps weights hcanonical φ
    (MvPolynomial.monomial α.val 1) hdegree
  simpa [evaluationVector, MvPolynomial.eval_monomial] using h

/-- The same rational coefficients reconstruct every instance-assignment
evaluation, without any condition on the assignment or its variable type. -/
theorem spanCondition_gives_evaluationVector_identity {D X : Type} [Fintype D]
    (Γ : Language D) (d : ℕ) (label : D → ℚ) (hspan : SpanCondition Γ d label) :
    ∃ weights : CoveredEndomorphism Γ → ℚ,
      ∀ φ : X → D, evaluationVector d label φ =
        ∑ e : CoveredEndomorphism Γ,
          weights e • evaluationVector d label (e.val.val ∘ φ) := by
  obtain ⟨weights, hcanonical⟩ := spanCondition_gives_canonical_identity Γ d label hspan
  exact ⟨weights, fun φ => canonical_evaluation_identity_lifts_vectors d label
    (fun e : CoveredEndomorphism Γ => e.val.val) weights hcanonical φ⟩

namespace Reconstruction

variable {D X : Type} [Fintype D] {Γ : Language D}

def solutionsInSubdomain (P : Instance Γ X) (A : Finset D) : Set (X → D) :=
  {φ | φ ∈ P.Solutions ∧ ∀ x : X, φ x ∈ A}

/-- Original solutions whose entire range lies in some nonempty Taylor
subdomain; the same original rational labels are retained. -/
def taylorSubdomainSolutions (P : Instance Γ X) : Set (X → D) :=
  {φ | φ ∈ P.Solutions ∧ ∃ A : Finset D, IsTaylorSubdomain Γ A ∧ ∀ x : X, φ x ∈ A}

theorem taylorSubdomainSolutions_subset (P : Instance Γ X) :
    taylorSubdomainSolutions P ⊆ P.Solutions := fun _ hφ => hφ.1

/-- A covering subdomain only needs to contain the endomorphism's image. -/
theorem covered_endomorphism_maps_to_taylorSubdomainSolutions
    (P : Instance Γ X) (e : CoveredEndomorphism Γ) (φ : X → D) (hφ : φ ∈ P.Solutions) :
    (e.val.val ∘ φ) ∈ taylorSubdomainSolutions P := by
  obtain ⟨A, hA, hcover⟩ := e.property
  exact ⟨endomorphism_maps_solution e.val P hφ, A, hA, fun x => hcover (φ x)⟩

/-- The finite-span condition gives the vector-space form of Proposition 5.2,
using evaluations of actual original solutions throughout. -/
theorem numericalSpan_eq_taylorSubdomain_span (d : ℕ) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) (P : Instance Γ X) :
    numericalSpan d label P.Solutions = numericalSpan d label (taylorSubdomainSolutions P) := by
  classical
  obtain ⟨weights, hidentity⟩ := spanCondition_gives_evaluationVector_identity (X := X) Γ d label hspan
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    rw [hidentity φ]
    apply Submodule.sum_mem
    intro e he
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨e.val.val ∘ φ,
      covered_endomorphism_maps_to_taylorSubdomainSolutions P e φ hφ, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    exact Submodule.subset_span ⟨φ, hφ.1, rfl⟩

/-- The Taylor-range solution span is the supremum of the spans obtained in
each actual nonempty Taylor subdomain. -/
theorem taylorSubdomain_span_eq_iSup (d : ℕ) (label : D → ℚ) (P : Instance Γ X) :
    numericalSpan d label (taylorSubdomainSolutions P) =
      ⨆ A : Finset D, ⨆ _ : IsTaylorSubdomain Γ A,
        numericalSpan d label (solutionsInSubdomain P A) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨hsolution, A, hA, hrange⟩ := hφ
    have hle : numericalSpan d label (solutionsInSubdomain P A) ≤
        ⨆ B : Finset D, ⨆ _ : IsTaylorSubdomain Γ B,
          numericalSpan d label (solutionsInSubdomain P B) :=
      le_iSup_of_le A (le_iSup_of_le hA le_rfl)
    exact hle (Submodule.subset_span ⟨φ, ⟨hsolution, hrange⟩, rfl⟩)
  · apply iSup_le
    intro A
    apply iSup_le
    intro hA
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    exact Submodule.subset_span ⟨φ, ⟨hφ.1, A, hA, hφ.2⟩, rfl⟩

theorem numericalSpan_eq_iSup_taylorSubdomains (d : ℕ) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) (P : Instance Γ X) :
    numericalSpan d label P.Solutions =
      ⨆ A : Finset D, ⨆ _ : IsTaylorSubdomain Γ A,
        numericalSpan d label (solutionsInSubdomain P A) := by
  rw [numericalSpan_eq_taylorSubdomain_span d label hspan P,
    taylorSubdomain_span_eq_iSup]

end Reconstruction

end ImpDichotomy

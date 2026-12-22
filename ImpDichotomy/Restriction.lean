import ImpDichotomy.SpanIdentity

/-!
# Semantic reduction to Taylor subdomains

This file proves the vanishing equivalence in Proposition 5.2 of
*A Dichotomy Theorem for CSP-Based Ideal Membership*, starting from the actual
finite-span condition. It uses the coefficients furnished by that condition
and the fact that endomorphisms send solutions to solutions.

Only semantic correctness is claimed here. No algorithm for Taylor languages,
polynomial running-time bound, or computational complexity dichotomy is
asserted by this theorem.
-/

namespace ImpDichotomy

open scoped BigOperators

variable {D X : Type} [Fintype D] {Γ : Language D}

/-- Under the finite-span condition, vanishing on all solutions is equivalent
to vanishing on the solutions taking values in Taylor subdomains.

The same rational labels and the same polynomial are used throughout. -/
theorem mem_vanishingIdeal_iff_vanishes_on_taylor_subdomains
    (d : ℕ) (label : D → ℚ) (hspan : SpanCondition Γ d label)
    (P : Instance Γ X) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    f ∈ P.vanishingIdeal label ↔
      ∀ A : Finset D, IsTaylorSubdomain Γ A →
        ∀ φ ∈ P.Solutions, (∀ x : X, φ x ∈ A) → evaluate label φ f = 0 := by
  constructor
  · intro hvanishing A hA φ hφ himage
    exact (mem_vanishingIdeal P label f).mp hvanishing φ hφ
  · intro hrestricted
    obtain ⟨weights, hcanonical⟩ :=
      spanCondition_gives_canonical_identity Γ d label hspan
    apply (mem_vanishingIdeal P label f).mpr
    intro φ hφ
    have hcovered (e : CoveredEndomorphism Γ) :
        evaluate label (e.val.val ∘ φ) f = 0 := by
      obtain ⟨A, hA, hcover⟩ := e.property
      exact hrestricted A hA (e.val.val ∘ φ)
        (endomorphism_maps_solution e.val P hφ) (fun x => hcover (φ x))
    have hreconstruction : evaluate label φ f =
        ∑ e : CoveredEndomorphism Γ,
          weights e * evaluate label (e.val.val ∘ φ) f :=
      canonical_evaluation_identity_lifts d label
        (fun e : CoveredEndomorphism Γ => e.val.val) weights hcanonical φ f hf
    rw [hreconstruction]
    apply Finset.sum_eq_zero
    intro e he
    rw [hcovered e, mul_zero]

end ImpDichotomy

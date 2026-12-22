import ImpDichotomy.CSP.ScopedNativePaths

/-! # Actual native path supports give the exact scoped coded path supports -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

theorem nativePath_coded_supports (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) {x y : P.vars}
    (path : Heterogeneous.ConstraintPath (P.domainSystem A) x y)
    (a : (A.domains x.val : Set D)) (b : (A.domains y.val : Set D))
    (h : path.Supports a b) :
    (P.nativePathToCoded A path).Supports (P.withDomains A.domains).codedDomains a.val b.val := by
  induction path with
  | nil => exact ⟨congrArg Subtype.val h, a.property⟩
  | transport e =>
      cases e
      exact ⟨congrArg Subtype.val h, a.property⟩
  | step j i i' =>
      obtain ⟨t, ht, _, hti, hti'⟩ := h
      have hlink : ((P.withDomains A.domains).codedScopeLink j i i').Supports
          (P.withDomains A.domains).codedDomains a.val b.val := by
        apply ((P.withDomains A.domains).codedScopeLink_supports_iff j i i' a.val b.val).mpr
        apply (ScopedConstraint.mem_binaryProjection _ A.domains i i' a.val b.val).mpr
        exact ⟨fun q => (t q).val, ht, fun q => (t q).property,
          congrArg Subtype.val hti, congrArg Subtype.val hti'⟩
      exact ⟨b.val, hlink, rfl, b.property⟩
  | append p q ihp ihq =>
      obtain ⟨c, hac, hcb⟩ := h
      exact (ihp a c hac).append (ihq c b hcb)

theorem native_linkedPairs_valueConnected (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) {x y : P.vars}
    {a : (A.domains x.val : Set D)} {b : (A.domains y.val : Set D)}
    (h : (a, b) ∈ (P.domainSystem A).LinkedPairs x y) :
    (P.withDomains A.domains).ValueConnected (x.val, a.val) (y.val, b.val) := by
  obtain ⟨path, hp⟩ := h
  exact (P.withDomains A.domains).coded_pathSupports_valueConnected _
    (P.nativePath_coded_supports A path a b hp)

end ImpDichotomy.CSP.ScopedInstance

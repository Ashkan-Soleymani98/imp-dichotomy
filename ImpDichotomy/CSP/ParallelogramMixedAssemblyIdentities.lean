import ImpDichotomy.CSP.ParallelogramMixedProjections

/-! # Exact projections of assembled mixed finite domains -/

namespace ImpDichotomy.CSP.ScopedInstance.ClosedDomains

open Heterogeneous.NativeParallelogram

variable {X D : Type} [DecidableEq X] {r : ℕ} {w : (Fin r → D) → D}

theorem mixed_originalPart (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w) : (mixed free B C).originalPart free=B :=
  ClosedDomains.eq_of_domains_eq _ _ rfl

theorem mixed_replacementPart (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w)
    (hfree : ∀ x : free,B.domains x.val=C.domains (.inl x)) :
    (mixed free B C).replacementPart free=C :=
  ClosedDomains.eq_of_domains_eq _ _ (funext (mixed_embedding free B C hfree))

end ImpDichotomy.CSP.ScopedInstance.ClosedDomains

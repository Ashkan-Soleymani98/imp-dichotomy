import ImpDichotomy.CSP.ReductionStrategy

/-! # Literal domain and reduction certificates under variable selection

This operation selects existing coordinates. It transports the same binary
term in an absorbing certificate, and preserves actual coordinate minimality.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X Y D : Type} {r : ℕ} {w : (Fin r → D) → D}

def ClosedDomains.comap (E : ClosedDomains (X := Y) w) (f : X → Y) :
    ClosedDomains (X := X) w where
  domains := fun x => E.domains (f x)
  closed := fun x => E.closed (f x)

theorem HasReductionType.comap {P : ScopedInstance Y D} {Q : ScopedInstance X D}
    {kind : ReductionKind} {A B : ClosedDomains (X := Y) w}
    (h : HasReductionType P kind A B) (f : X → Y)
    (hf : ∀ x∈Q.vars,f x∈P.vars) :
    HasReductionType Q kind (A.comap f) (B.comap f) := by
  refine ⟨fun x => h.1 (f x),?_⟩
  cases kind with
  | absorbing =>
      obtain ⟨term,hterm⟩ := h.2
      exact ⟨term,fun x hx => hterm (f x) (hf x hx)⟩
  | central => exact fun x hx => h.2 (f x) (hf x hx)
  | pc => exact fun x hx => h.2 (f x) (hf x hx)
  | linear => exact fun x hx => h.2 (f x) (hf x hx)

theorem IsMinimalReductionOfType.comap {P : ScopedInstance Y D} {Q : ScopedInstance X D}
    {kind : ReductionKind} {A B : ClosedDomains (X := Y) w}
    (h : IsMinimalReductionOfType P kind A B) (f : X → Y)
    (hf : ∀ x∈Q.vars,f x∈P.vars) :
    IsMinimalReductionOfType Q kind (A.comap f) (B.comap f) := by
  refine ⟨h.1.comap f hf,?_⟩
  cases kind with
  | absorbing =>
      obtain ⟨term,hterm⟩ := h.2
      exact ⟨term,fun x hx => hterm (f x) (hf x hx)⟩
  | central => exact fun x hx => h.2 (f x) (hf x hx)
  | pc => exact fun x hx => h.2 (f x) (hf x hx)
  | linear => exact fun x hx => h.2 (f x) (hf x hx)

end ImpDichotomy.CSP.ScopedInstance

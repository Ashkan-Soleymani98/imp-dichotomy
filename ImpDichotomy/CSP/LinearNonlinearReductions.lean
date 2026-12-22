import ImpDichotomy.CSP.MinimalLinearClassReduction

/-!
# Algebraic minimal linear restrictions without a center-priority guard

The source projection lemmas require the displayed ambient algebra to
have no proper binary absorber. They do not require absence of centers.
This record retains precisely that guard and actual minimal nonempty
linear subuniverses. It is deliberately separate from an ordinary
priority-respecting linear strategy step.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D}

structure AlgebraicMinimalLinearReduction (P : ScopedInstance X D)
    (A B : ClosedDomains (X := X) w) : Prop where
  subset : A.subset B
  no_binary : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x)
  minimal : ∀ x∈P.vars,
    IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation x)) (A.relative B x)

theorem linearClassReduction_algebraic [DecidableEq X] [Fintype D] [DecidableEq D]
    (P : ScopedInstance X D) (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars,α x∈A.domains x.val) (hid : IsIdempotent w) (hr : 2≤r)
    (hno : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x)) :
    AlgebraicMinimalLinearReduction P A (P.linearClassReduction A α hα hid) := by
  refine ⟨P.linearClassReduction_subset A α hα hid,hno,?_⟩
  intro x hx
  rw [P.linearClassReduction_relative A α hα hid ⟨x,hx⟩]
  exact linearKernel_class_isMinimal (restrictedOperation_idempotent (A.closed x) hid) hr _

end ImpDichotomy.CSP.ScopedInstance

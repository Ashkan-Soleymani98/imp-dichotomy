import ImpDichotomy.CSP.ReductionStrategy

/-! # The actual zero-length strategy on a feasible one-consistent instance -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

def initialStrategy (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (hone : P.IsOneConsistent) (hne : P.NonemptyDomains)
    (hnull : P.NullaryFeasible) : ReductionStrategy P w where
  length := 0
  stages := fun _ => A
  initial := hA
  kinds := Fin.elim0
  step := fun i => i.elim0
  proper := fun i => i.elim0
  oneConsistent := by intro _; simpa only [hA] using hone
  nonempty := by intro _; simpa only [hA] using hne
  nullary := hnull

theorem initialStrategy_minimal (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (hone : P.IsOneConsistent) (hne : P.NonemptyDomains)
    (hnull : P.NullaryFeasible) : (P.initialStrategy A hA hone hne hnull).IsMinimal :=
  fun i => i.elim0

end ImpDichotomy.CSP.ScopedInstance

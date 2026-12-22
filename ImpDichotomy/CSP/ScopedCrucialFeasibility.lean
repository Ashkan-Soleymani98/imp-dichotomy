import ImpDichotomy.CSP.CrucialStableVariables
import ImpDichotomy.CSP.ScopedDomainSystems

/-!
# A disconnected crucial fork system has no nullary constraint

Cruciality makes the actual incidence graph connected. A nullary
constraint would be isolated and force the fork graph to have a single
vertex, hence be connected. Thus every original physical scope is
nonempty, which discharges feasible-nullary guards in the cover strategy
construction without an ambient solution assumption.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
  {w : (Fin r → D) → D} {P : ScopedInstance X D}
  {A T : ClosedDomains (X := X) w}

theorem nullaryFeasible_of_crucial_forks_not_connected
    (F : ForkData (P.domainSystem A) (P.domainOperations A))
    (hcr : (P.domainSystem A).IsCrucial (P.domainOperations A) (fun x => A.relative T x.val))
    (hnot : ¬F.IsConnected) : P.NullaryFeasible := by
  intro c hc hscope
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨i⟩ := F.nonempty_index_of_crucial_not_connected hcr hnot j
  exact (hscope ⟨i.val,i.property⟩).elim

end ImpDichotomy.CSP.ScopedInstance

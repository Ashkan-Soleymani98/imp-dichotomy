import ImpDichotomy.Complexity.MaintainedCrucialCertificate

/-! # Exact raw representation and algebra guards of the actual representative query -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (P : ScopedInstance (Fin n) D) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)

theorem representative_boundedArity :
    (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).BoundedArity R :=
  selectedInstance_boundedArity P (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.get
    (fun i => (LocalWeakeningMachine.poolInstance w P hbound P.domains).scopes_subset _ (List.get_mem _ i)) _ (fun i =>
    LocalWeakeningMachine.poolInstance_boundedArity P hbound P.domains _ (List.get_mem _ i))

theorem representative_tables_closed :
    ∀ c∈(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)) :=
  selectedInstance_tables_closed P (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.get
    (fun i => (LocalWeakeningMachine.poolInstance w P hbound P.domains).scopes_subset _ (List.get_mem _ i)) _ (fun i =>
    LocalWeakeningMachine.poolInstance_tables_closed P hbound P.domains _ (List.get_mem _ i))

theorem actual_representative_query_represents (hm : 2 ≤ m) (charts : Data)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hflags : (crucialState w hm R charts solve raw).2.2=
      pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)) :
    ScopedInstanceMachine.Represents (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags)
      (CrucialRepresentativeMachine.query (crucialState w hm R charts solve raw)) := by
  let state := crucialState w hm R charts solve raw
  have href : state.1=(namedProbes w hm (charts,raw),raw) := CrucialIterationMachine.run_reference solve _
  have heq : state=((namedProbes w hm (charts,raw),raw),(state.2.1,
      pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw))) :=
    Prod.ext href (Prod.ext rfl hflags)
  change ScopedInstanceMachine.Represents _ (CrucialRepresentativeMachine.query state)
  rw [heq]
  exact LocalWeakeningMachine.availableRepresentatives_represents P hbound raw hraw flags _ _

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

import ImpDichotomy.Complexity.AvailableCrucialInstances

/-! # Exact typed first-representative output of the actual maximal-pool run -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CrucialMaskMachine CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}

theorem representative_run_spec (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (probes : List (CrucialFibreCoverageMachine.Probe (D := D)))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) :
    let state := CrucialIterationMachine.run solve (MaximalCrucialQueryMachine.setup (R := R) w (probes,raw))
    ∃ flags : Fin (poolInstance w P hcard P.domains).constraints.length → Bool,
      state.2.2=pack flags (indexedAvailable (w := w) P hcard raw hraw) ∧
      CoverageDeletion.Upward Finset.univ (active flags)
        (poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw)) ∧
      ScopedInstanceMachine.Represents (availableRepresentatives (w := w) P hcard raw hraw flags)
        (CrucialRepresentativeMachine.query state) ∧
      ∀ i,CoverageDeletion.Minimal (active flags)
        (poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw)) i →
        CrucialFibreCoverageMachine.full solve (probes,CrucialMaskMachine.query
          (raw,pack (removeFlags (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw) flags i)
            (indexedAvailable (w := w) P hcard raw hraw)))=true := by
  let pool := indexedAvailable (w := w) P hcard raw hraw
  let typed := (poolInstance w P hcard P.domains).constraints.get
  have hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i) :=
    indexedAvailable_represents P hcard raw hraw
  have hrefl := poolLe_reflexive P.domains pool typed hreps
  have htrans := poolLe_transitive P.domains pool typed hreps
  obtain ⟨flags,hflags,hup,hfull⟩ := CrucialIterationMachine.run_pool_terminal solve (probes,raw) pool
    (by simpa only [hraw.2.1] using hrefl) (by simpa only [hraw.2.1] using htrans)
  dsimp only
  rw [setup_indexedAvailable P hcard raw hraw probes]
  refine ⟨flags,hflags,?_,?_,?_⟩
  · simpa only [hraw.2.1] using hup
  · have href := CrucialIterationMachine.run_reference solve ((probes,raw),pack (fun _ => true) pool)
    have heq : CrucialIterationMachine.run solve ((probes,raw),pack (fun _ => true) pool)=
        ((probes,raw),((CrucialIterationMachine.run solve ((probes,raw),pack (fun _ => true) pool)).2.1,
          pack flags pool)) := Prod.ext href (Prod.ext rfl hflags)
    rw [heq]
    exact availableRepresentatives_represents P hcard raw hraw flags probes _
  · simpa only [hraw.2.1] using hfull

end ImpDichotomy.Complexity.LocalWeakeningMachine

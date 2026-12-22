import ImpDichotomy.Complexity.CrucialMaskPreorder

/-! # Literal upward-pool invariant for the actual maximal-query loop -/

namespace ImpDichotomy.Complexity.CrucialIterationMachine

open CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

theorem round_upward (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (reference : CrucialRoundMachine.Reference (D := D)) (pool : Fin N→Clause (D := D))
    (hrefl : Reflexive (poolLe reference.2.2.1 pool)) (htrans : Transitive (poolLe reference.2.2.1 pool))
    (flags : Fin N→Bool)
    (hup : CoverageDeletion.Upward Finset.univ (active flags) (poolLe reference.2.2.1 pool)) :
    ∃next : Fin N→Bool,
      (CrucialRoundMachine.round solve (reference,pack flags pool)).2=pack next pool ∧
      CoverageDeletion.Upward Finset.univ (active next) (poolLe reference.2.2.1 pool) := by
  cases hf : (CrucialRoundMachine.round solve (reference,pack flags pool)).1
  · exact ⟨flags,congrArg Prod.snd (CrucialRoundMachine.round_failed solve _ hf),hup⟩
  · obtain ⟨i,hi,henabled,hminimal,_⟩ := CrucialRoundMachine.round_changed solve (reference,pack flags pool) hf
    let j : Fin N := ⟨i.val,by simpa only [pack,List.length_ofFn] using i.isLt⟩
    have hget : (pack flags pool).get i=(flags j,pool j) := by simp [pack,j]
    have hflag : flags j=true := by simpa only [hget] using henabled
    have hm : CoverageDeletion.Minimal (active flags) (poolLe reference.2.2.1 pool) j :=
      ⟨(mem_active flags j).mpr hflag,(minimal_pack _ _ _ j).mp (by simpa only [hget] using hminimal)⟩
    refine ⟨removeFlags reference.2.2.1 pool flags j,?_,?_⟩
    · rw [hi,hget]
      exact remove_pack _ _ hrefl flags j
    · rw [active_removeFlags]
      exact hup.remove htrans hm

theorem advance_upward (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (reference : CrucialRoundMachine.Reference (D := D)) (pool : Fin N→Clause (D := D))
    (hrefl : Reflexive (poolLe reference.2.2.1 pool)) (htrans : Transitive (poolLe reference.2.2.1 pool))
    (a : Unit) (flags : Fin N→Bool) (running : Bool)
    (hup : CoverageDeletion.Upward Finset.univ (active flags) (poolLe reference.2.2.1 pool)) :
    ∃(next : Fin N→Bool) (nextRunning : Bool),
      advance solve (a,(reference,(running,pack flags pool)))=(reference,(nextRunning,pack next pool)) ∧
      CoverageDeletion.Upward Finset.univ (active next) (poolLe reference.2.2.1 pool) := by
  cases running
  · exact ⟨flags,false,rfl,hup⟩
  · obtain ⟨next,hnext,hupnext⟩ := round_upward solve reference pool hrefl htrans flags hup
    refine ⟨next,(CrucialRoundMachine.round solve (reference,pack flags pool)).1,?_,hupnext⟩
    dsimp only [advance]
    simp only [if_true]
    congr 1
    exact Prod.ext rfl hnext

theorem fold_upward (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (reference : CrucialRoundMachine.Reference (D := D)) (pool : Fin N→Clause (D := D))
    (hrefl : Reflexive (poolLe reference.2.2.1 pool)) (htrans : Transitive (poolLe reference.2.2.1 pool))
    (xs : List Unit) (flags : Fin N→Bool) (running : Bool)
    (hup : CoverageDeletion.Upward Finset.univ (active flags) (poolLe reference.2.2.1 pool)) :
    ∃(next : Fin N→Bool) (nextRunning : Bool),
      FoldMachine.fold (advance solve) xs (reference,(running,pack flags pool))=(reference,(nextRunning,pack next pool)) ∧
      CoverageDeletion.Upward Finset.univ (active next) (poolLe reference.2.2.1 pool) := by
  induction xs generalizing flags running with
  | nil => exact ⟨flags,running,rfl,hup⟩
  | cons a xs ih =>
    obtain ⟨next,nextRunning,heq,hupnext⟩ := advance_upward solve reference pool hrefl htrans a flags running hup
    rw [FoldMachine.fold_cons,heq]
    exact ih next nextRunning hupnext

theorem run_upward (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (reference : CrucialRoundMachine.Reference (D := D)) (pool : Fin N→Clause (D := D))
    (hrefl : Reflexive (poolLe reference.2.2.1 pool)) (htrans : Transitive (poolLe reference.2.2.1 pool)) :
    ∃next : Fin N→Bool,
      (run solve (reference,pack (fun _=>true) pool)).2.2=pack next pool ∧
      CoverageDeletion.Upward Finset.univ (active next) (poolLe reference.2.2.1 pool) := by
  have hup : CoverageDeletion.Upward Finset.univ (active (fun _:Fin N=>true)) (poolLe reference.2.2.1 pool) := by
    refine ⟨Finset.subset_univ _,?_⟩
    intro i hi j hj hle
    exact (mem_active _ j).mpr rfl
  obtain ⟨next,nextRunning,heq,hupnext⟩ := fold_upward solve reference pool hrefl htrans
    (setup (reference,pack (fun _=>true) pool)).1 (fun _=>true) true hup
  exact ⟨next,congrArg (fun state=>state.2.2) heq,hupnext⟩

end ImpDichotomy.Complexity.CrucialIterationMachine

import ImpDichotomy.Complexity.CrucialIterationPreorder

/-! # Maximal literal class-trial contract for represented weakening pools -/

namespace ImpDichotomy.Complexity.CrucialIterationMachine

open CSP.Relations CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

theorem run_pool_terminal (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (reference : CrucialRoundMachine.Reference (D := D)) (pool : Fin N→Clause (D := D))
    (hrefl : Reflexive (poolLe reference.2.2.1 pool)) (htrans : Transitive (poolLe reference.2.2.1 pool)) :
    ∃next : Fin N→Bool,
      (run solve (reference,pack (fun _=>true) pool)).2.2=pack next pool ∧
      CoverageDeletion.Upward Finset.univ (active next) (poolLe reference.2.2.1 pool) ∧
      ∀i,CoverageDeletion.Minimal (active next) (poolLe reference.2.2.1 pool) i →
        CrucialFibreCoverageMachine.full solve (reference.1,CrucialMaskMachine.query
          (reference.2,pack (removeFlags reference.2.2.1 pool next i) pool))=true := by
  obtain ⟨next,hnext,hup⟩ := run_upward solve reference pool hrefl htrans
  refine ⟨next,hnext,hup,?_⟩
  have hr : (CrucialRoundMachine.round solve (reference,pack next pool)).1=false := by
    have h := run_round_terminal solve (reference,pack (fun _=>true) pool)
    rw [run_reference,hnext] at h
    exact h
  intro i hi
  let j : Fin (pack next pool).length := ⟨i.val,by simp only [pack,List.length_ofFn]; exact i.isLt⟩
  have hget : (pack next pool).get j=(next i,pool i) := by simp [pack,j]
  have hflag : ((pack next pool).get j).1=true := by
    rw [hget]
    exact (mem_active next i).mp hi.1
  have hminimal : CrucialMaskMachine.minimal
      (pack next pool,(((pack next pool).get j).2,reference.2.2.1))=true := by
    rw [hget]
    exact (minimal_pack _ _ _ i).mpr hi.2
  have htrial := CrucialRoundMachine.round_terminal solve (reference,pack next pool) hr j hflag hminimal
  rw [hget] at htrial
  have heq : CrucialRoundMachine.trial ((next i,pool i),(j.val,(reference,pack next pool)))=
      pack (removeFlags reference.2.2.1 pool next i) pool := remove_pack _ _ hrefl next i
  rw [heq] at htrial
  exact htrial

theorem run_pool_not_full (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (reference : CrucialRoundMachine.Reference (D := D)) (pool : Fin N→Clause (D := D))
    (next : Fin N→Bool)
    (hnext : (run solve (reference,pack (fun _=>true) pool)).2.2=pack next pool)
    (h : CrucialFibreCoverageMachine.full solve
      (reference.1,CrucialMaskMachine.query (reference.2,pack (fun _=>true) pool))=false) :
    CrucialFibreCoverageMachine.full solve (reference.1,CrucialMaskMachine.query (reference.2,pack next pool))=false := by
  have hbad := run_notFull solve (reference,pack (fun _=>true) pool) h
  dsimp only [NotFull] at hbad
  rw [run_reference,hnext] at hbad
  exact hbad

end ImpDichotomy.Complexity.CrucialIterationMachine

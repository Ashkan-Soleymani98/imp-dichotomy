import ImpDichotomy.Complexity.MachineCrucialIteration

/-! # Termination and literal trial-coverage guarantees of the actual loop -/

namespace ImpDichotomy.Complexity.CrucialIterationMachine

variable {D : Type} [Fintype D] [DecidableEq D]

theorem fold_reference (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    (FoldMachine.fold (advance solve) xs state).1=state.1 := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_reference]

theorem fold_stopped (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : state.2.1=false) : FoldMachine.fold (advance solve) xs state=state := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [FoldMachine.fold_cons,advance,h,Bool.false_eq_true,if_false] using ih

theorem fold_halts (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (hbudget : CrucialMaskMachine.mass state.2.2 < xs.length) :
    (FoldMachine.fold (advance solve) xs state).2.1=false := by
  induction xs generalizing state with
  | nil => simp only [List.length_nil] at hbudget; omega
  | cons a xs ih =>
    cases hf : state.2.1
    · rw [fold_stopped solve _ state hf]
      exact hf
    · rw [FoldMachine.fold_cons]
      cases hn : (CrucialRoundMachine.round solve (state.1,state.2.2)).1
      · have hnext : (advance solve (a,state)).2.1=false := by simp only [advance,hf,if_true]; exact hn
        rw [fold_stopped solve xs _ hnext]
        exact hnext
      · apply ih
        have hdrop := CrucialRoundMachine.round_mass_lt solve (state.1,state.2.2) hn
        have heq : (advance solve (a,state)).2.2=(CrucialRoundMachine.round solve (state.1,state.2.2)).2 := by
          simp only [advance,hf,if_true]
        rw [heq]
        simp only [List.length_cons] at hbudget
        dsimp only at hdrop
        omega

def StoppedValid (solve : ScopedInstanceMachine.Data (D := D)→Bool) (state : State (D := D)) : Prop :=
  state.2.1=false → (CrucialRoundMachine.round solve (state.1,state.2.2)).1=false

theorem advance_stoppedValid (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D))
    (h : StoppedValid solve state) : StoppedValid solve (advance solve (a,state)) := by
  cases hf : state.2.1
  · simpa only [advance,hf,Bool.false_eq_true,if_false] using h
  · intro hn
    have hr : (CrucialRoundMachine.round solve (state.1,state.2.2)).1=false := by
      simpa only [advance,hf,if_true] using hn
    have heq := CrucialRoundMachine.round_failed solve (state.1,state.2.2) hr
    simpa only [advance,hf,if_true,heq] using hr

theorem fold_stoppedValid (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : StoppedValid solve state) : StoppedValid solve (FoldMachine.fold (advance solve) xs state) := by
  induction xs generalizing state with
  | nil => exact h
  | cons a xs ih => rw [FoldMachine.fold_cons]; exact ih _ (advance_stoppedValid solve a state h)

def NotFull (solve : ScopedInstanceMachine.Data (D := D)→Bool) (state : State (D := D)) : Prop :=
  CrucialFibreCoverageMachine.full solve (state.1.1,CrucialMaskMachine.query (state.1.2,state.2.2))=false

theorem advance_notFull (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D))
    (h : NotFull solve state) : NotFull solve (advance solve (a,state)) := by
  dsimp only [advance]
  split
  · exact CrucialRoundMachine.round_not_full solve (state.1,state.2.2) h
  · exact h

theorem fold_notFull (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : NotFull solve state) : NotFull solve (FoldMachine.fold (advance solve) xs state) := by
  induction xs generalizing state with
  | nil => exact h
  | cons a xs ih => rw [FoldMachine.fold_cons]; exact ih _ (advance_notFull solve a state h)

theorem run_reference (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D)) :
    (run solve input).1=input.1 := fold_reference solve _ _

theorem run_halts (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D)) :
    (run solve input).2.1=false := by
  apply fold_halts
  have hm := CrucialMaskMachine.mass_le_length input.2
  simp only [setup,List.length_append,List.length_map,List.length_singleton]
  omega

theorem run_round_terminal (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D)) :
    (CrucialRoundMachine.round solve ((run solve input).1,(run solve input).2.2)).1=false := by
  have hi : StoppedValid solve (setup input).2 := by intro h; cases h
  exact (fold_stoppedValid solve _ _ hi) (run_halts solve input)

theorem run_notFull (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D))
    (h : CrucialFibreCoverageMachine.full solve (input.1.1,CrucialMaskMachine.query (input.1.2,input.2))=false) :
    NotFull solve (run solve input) := fold_notFull solve _ _ h

theorem run_terminal_trials (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D)) :
    ∀i : Fin (run solve input).2.2.length,((run solve input).2.2.get i).1=true →
      CrucialMaskMachine.minimal ((run solve input).2.2,
        (((run solve input).2.2.get i).2,input.1.2.2.1))=true →
      CrucialFibreCoverageMachine.full solve (input.1.1,
        CrucialMaskMachine.query (input.1.2,CrucialRoundMachine.trial
          ((run solve input).2.2.get i,(i.val,(input.1,(run solve input).2.2)))))=true := by
  have h := CrucialRoundMachine.round_terminal solve ((run solve input).1,(run solve input).2.2)
    (run_round_terminal solve input)
  simpa only [run_reference] using h

end ImpDichotomy.Complexity.CrucialIterationMachine

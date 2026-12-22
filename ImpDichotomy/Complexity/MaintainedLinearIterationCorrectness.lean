import ImpDichotomy.Complexity.MachineMaintainedLinearIteration

/-!
# Genuine rank termination and explicit stopping cases of the linear loop

Each continuing round strictly lowers the sum of actual current prime
kernel dimensions. Fuel is a fixed number of markers per explicitly
declared reference name, plus one. Correctness of CSP callback answers is
not needed for this progress theorem. Their preservation meaning and the
interpretation of no eligible cut remain separate semantic obligations.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearIterationMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem fold_stopped (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : state.1=false) : FoldMachine.fold (advance w hm R solve) xs state=state := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [FoldMachine.fold_cons,advance,h,Bool.false_eq_true,if_false] using ih

theorem advance_live_rank_drop (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D))
    (hcolumns : ∀q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val state.2.2).Nodup)
    (hlive : state.1=true) (hnext : (advance w hm R solve (a,state)).1=true) :
    MaintainedEquationChartMachine.rank w hm (advance w hm R solve (a,state)).2 <
      MaintainedEquationChartMachine.rank w hm state.2 := by
  have hg : go w hm R solve state.2=true := by simpa only [advance,hlive,if_true] using hnext
  obtain ⟨hold,hfull,hselected,hnew⟩ := (go_spec w hm R solve state.2).mp hg
  have hdrop := MaintainedLinearRoundMachine.selected_rank_drop w hm R solve state.2 hcolumns hold hselected hnew
  simpa only [advance,hlive,if_true,next,hg] using hdrop

theorem fold_halts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (hcolumns : ∀q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val state.2.2).Nodup)
    (hbudget : MaintainedEquationChartMachine.rank w hm state.2 < xs.length) :
    (FoldMachine.fold (advance w hm R solve) xs state).1=false := by
  induction xs generalizing state with
  | nil => simp only [List.length_nil] at hbudget; omega
  | cons a xs ih =>
    cases hlive : state.1
    · rw [fold_stopped w hm R solve _ state hlive]
      exact hlive
    · rw [FoldMachine.fold_cons]
      cases hnext : (advance w hm R solve (a,state)).1
      · rw [fold_stopped w hm R solve xs _ hnext]
        exact hnext
      · apply ih
        · simpa only [advance_reference] using hcolumns
        · have hd := advance_live_rank_drop w hm R solve a state hcolumns hlive hnext
          simp only [List.length_cons] at hbudget
          omega

def StoppedValid (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (state : State (D := D)) : Prop :=
  state.1=false → go w hm R solve state.2=false

theorem advance_stoppedValid (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D))
    (h : StoppedValid w hm R solve state) : StoppedValid w hm R solve (advance w hm R solve (a,state)) := by
  cases hlive : state.1
  · simpa only [advance,hlive,Bool.false_eq_true,if_false] using h
  · intro hn
    have hg : go w hm R solve state.2=false := by simpa only [advance,hlive,if_true] using hn
    simpa only [advance,hlive,if_true,next,hg,Bool.false_eq_true,if_false] using hg

theorem fold_stoppedValid (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : StoppedValid w hm R solve state) :
    StoppedValid w hm R solve (FoldMachine.fold (advance w hm R solve) xs state) := by
  induction xs generalizing state with
  | nil => exact h
  | cons a xs ih => rw [FoldMachine.fold_cons]; exact ih _ (advance_stoppedValid w hm R solve a state h)

theorem run_halts (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D))
    (hcolumns : ∀q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val store.2).Nodup) :
    (run w hm R solve store).1=false := by
  change (FoldMachine.fold (advance w hm R solve) (fuel w hm store) (true,store)).1=false
  have hbudget : MaintainedEquationChartMachine.rank w hm store < (fuel w hm store).length := by
    have h := MaintainedEquationChartMachine.rank_le_fixed_slots w hm store
    rw [fuel_length]
    dsimp only [slotsPerVariable]
    nlinarith
  exact fold_halts w hm R solve (fuel w hm store) (true,store) hcolumns hbudget

theorem run_go_false (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D))
    (hcolumns : ∀q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val store.2).Nodup) :
    go w hm R solve (run w hm R solve store).2=false := by
  have hi : StoppedValid w hm R solve (setup w hm store).2 := by intro h; cases h
  exact (fold_stoppedValid w hm R solve _ _ hi) (run_halts w hm R solve store hcolumns)

theorem terminal_cases (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D))
    (hcolumns : ∀q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val store.2).Nodup) :
    let finalStore := (run w hm R solve store).2
    (MaintainedEquationChartMachine.run w hm finalStore).1=false ∨
      MaintainedLinearRoundMachine.full w hm solve finalStore=true ∨
      (MaintainedLinearRoundMachine.mixed w hm R solve finalStore).2.1=false ∨
      (MaintainedLinearRoundMachine.mixed w hm R solve finalStore).2.2.2.1=false := by
  have h := run_go_false w hm R solve store hcolumns
  simpa only [go,Bool.and_eq_false_eq_eq_false_or_eq_false,Bool.not_eq_false',or_assoc] using h

end ImpDichotomy.Complexity.MaintainedLinearIterationMachine

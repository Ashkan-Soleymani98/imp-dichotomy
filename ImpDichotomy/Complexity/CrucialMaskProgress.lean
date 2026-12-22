import ImpDichotomy.Complexity.MachineCrucialMaskRemoval

/-! # Strict all-array progress of actual selected-index mask deletion -/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D]

def weight (flag : Bool) : ℕ := if flag then 1 else 0

def mass : State (D := D)→ℕ
  | [] => 0
  | row::state => weight row.1+mass state

theorem weight_and_le (a b : Bool) : weight (a&&b) ≤ weight a := by
  cases a  <;> cases b  <;> decide

theorem mass_le_length (state : State (D := D)) : mass state ≤ state.length := by
  induction state with
  | nil => rfl
  | cons row state ih =>
    have hw : weight row.1 ≤ 1 := by cases row.1  <;> decide
    simp only [mass,List.length_cons]
    omega

theorem removeFrom_mass_le (context : RemoveContext (D := D)) (start : ℕ) (state : State (D := D)) :
    mass (IndexedContextMapMachine.mapFrom removeEntry context start state) ≤ mass state := by
  induction state generalizing start with
  | nil => rfl
  | cons row state ih =>
    have ht := ih (start+1)
    have hw : weight (removeEntry (row,(start,context))).1 ≤ weight row.1 := weight_and_le _ _
    change weight (removeEntry (row,(start,context))).1+
      mass (IndexedContextMapMachine.mapFrom removeEntry context (start+1) state) ≤ weight row.1+mass state
    omega

theorem removeFrom_mass_lt (context : RemoveContext (D := D)) (start : ℕ) (state : State (D := D))
    (i : ℕ) (hi : i < state.length) (htarget : context.1.1=start+i) (henabled : (state[i]).1=true) :
    mass (IndexedContextMapMachine.mapFrom removeEntry context start state) < mass state := by
  induction state generalizing start i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons row state ih =>
    cases i with
    | zero =>
      have hrow : row.1=true := henabled
      have hfalse : (removeEntry (row,(start,context))).1=false := by
        simp only [removeEntry,show start=context.1.1 by omega,decide_true,Bool.true_or,Bool.not_true,Bool.and_false]
      have ht := removeFrom_mass_le context (start+1) state
      change weight (removeEntry (row,(start,context))).1+
        mass (IndexedContextMapMachine.mapFrom removeEntry context (start+1) state) < weight row.1+mass state
      rw [hfalse,hrow]
      simp only [weight,Bool.false_eq_true,if_false,if_true]
      omega
    | succ i =>
      have hi' : i < state.length := by simp only [List.length_cons] at hi; omega
      have hflag : (state[i]).1=true := by simpa only [List.getElem_cons_succ] using henabled
      have ht := ih (start+1) i hi' (by omega) hflag
      have hw : weight (removeEntry (row,(start,context))).1 ≤ weight row.1 := weight_and_le _ _
      change weight (removeEntry (row,(start,context))).1+
        mass (IndexedContextMapMachine.mapFrom removeEntry context (start+1) state) < weight row.1+mass state
      omega

theorem remove_mass_lt (input : State (D := D)×RemoveContext (D := D))
    (hi : input.2.1.1 < input.1.length) (henabled : (input.1[input.2.1.1]).1=true) :
    mass (remove input) < mass input.1 :=
  removeFrom_mass_lt input.2 0 input.1 input.2.1.1 hi (by omega) henabled

end ImpDichotomy.Complexity.CrucialMaskMachine

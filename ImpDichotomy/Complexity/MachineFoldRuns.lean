import ImpDichotomy.Complexity.MachineFoldSteps

/-!
# Exact finite-machine executions of fold phases
-/

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition MachineEmbedding

variable {A B : Type} [Fintype A] [Fintype B]
variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ ProductMachine.Symbol A B)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ B) (default : B)

local notation "M" => computer tm inputAlphabet outputAlphabet default
local notation "E" => emptyCfg tm inputAlphabet outputAlphabet default
local notation "C" => callCfg tm inputAlphabet outputAlphabet default
local notation "R" => resultCfg tm inputAlphabet outputAlphabet default

def scanList_run (word : List (ListSymbol A)) (rest : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    EvalsToInTime (M).step (E .scanList (word.map .left ++ .separator :: rest)
        reversedList queue argument temporary accumulator)
      (some (E .scanState rest (word.reverse ++ reversedList) queue argument temporary accumulator))
      (word.length + 1) := by
  induction word generalizing reversedList with
  | nil => exact ⟨⟨1, scanList_separator_step tm inputAlphabet outputAlphabet default _ _ _ _ _ _⟩, le_refl _⟩
  | cons head word ih =>
    let htail := ih (head :: reversedList)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      List.cons_append, scanList_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def scanState_run (word : List B) (reversedList queue argument : List (ListSymbol A))
    (temporary accumulator : List B) :
    EvalsToInTime (M).step (E .scanState (word.map .right) reversedList queue argument temporary accumulator)
      (some (E .restoreList [] reversedList queue argument (word.reverse ++ temporary) accumulator))
      (word.length + 1) := by
  induction word generalizing temporary with
  | nil => exact ⟨⟨1, scanState_nil_step tm inputAlphabet outputAlphabet default _ _ _ _ _⟩, le_refl _⟩
  | cons head word ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      scanState_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreList_run (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    EvalsToInTime (M).step (E .restoreList [] reversedList queue argument temporary accumulator)
      (some (E .restoreState [] [] (reversedList.reverse ++ queue) argument temporary accumulator))
      (reversedList.length + 1) := by
  induction reversedList generalizing queue with
  | nil => exact ⟨⟨1, restoreList_nil_step tm inputAlphabet outputAlphabet default _ _ _ _⟩, le_refl _⟩
  | cons head reversedList ih =>
    let htail := ih (head :: queue)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreList_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreState_run (queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    EvalsToInTime (M).step (E .restoreState [] [] queue argument temporary accumulator)
      (some (E .collect [] [] queue argument [] (temporary.reverse ++ accumulator)))
      (temporary.length + 1) := by
  induction temporary generalizing accumulator with
  | nil => exact ⟨⟨1, restoreState_nil_step tm inputAlphabet outputAlphabet default _ _ _⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (head :: accumulator)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreState_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def collect_run (word : List A) (queue argument : List (ListSymbol A)) (accumulator : List B) :
    EvalsToInTime (M).step (E .collect [] [] (word.map .data ++ .separator :: queue) argument [] accumulator)
      (some (E .drainState [] [] queue ((word.map .data).reverse ++ argument) [] accumulator))
      (word.length + 1) := by
  induction word generalizing argument with
  | nil => exact ⟨⟨1, collect_separator_step tm inputAlphabet outputAlphabet default _ _ _⟩, le_refl _⟩
  | cons head word ih =>
    let htail := ih (.data head :: argument)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      List.cons_append, collect_data_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def drainState_run (queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    EvalsToInTime (M).step (E .drainState [] [] queue argument temporary accumulator)
      (some (C (.inr .restoreRight) [] queue argument (accumulator.reverse ++ temporary) []))
      (accumulator.length + 1) := by
  induction accumulator generalizing temporary with
  | nil => exact ⟨⟨1, drainState_nil_step tm inputAlphabet outputAlphabet default _ _ _⟩, le_refl _⟩
  | cons head accumulator ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      drainState_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreRight_run (sourceInput : List (tm.Γ tm.k₀)) (queue argument : List (ListSymbol A))
    (temporary : List B) :
    EvalsToInTime (M).step (C (.inr .restoreRight) sourceInput queue argument temporary [])
      (some (C (.inr .restoreLeft)
        (inputAlphabet.symm .separator :: temporary.reverse.map (fun b => inputAlphabet.symm (.right b)) ++ sourceInput)
        queue argument [] [])) (temporary.length + 1) := by
  induction temporary generalizing sourceInput with
  | nil => exact ⟨⟨1, restoreRight_nil_step tm inputAlphabet outputAlphabet default _ _ _⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (inputAlphabet.symm (.right head) :: sourceInput)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreRight_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreLeft_run (sourceInput : List (tm.Γ tm.k₀)) (queue argument : List (ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .restoreLeft) sourceInput queue argument [] [])
      (some (C (.inl tm.main)
        (argument.reverse.map (fun a => inputAlphabet.symm (argumentLetter a)) ++ sourceInput)
        queue [] [] [])) (argument.length + 1) := by
  induction argument generalizing sourceInput with
  | nil => exact ⟨⟨1, restoreLeft_nil_step tm inputAlphabet outputAlphabet default _ _⟩, le_refl _⟩
  | cons head argument ih =>
    let htail := ih (inputAlphabet.symm (argumentLetter head) :: sourceInput)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreLeft_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def gatherState_run (sourceOutput : List (tm.Γ tm.k₁)) (queue : List (ListSymbol A)) (temporary : List B) :
    EvalsToInTime (M).step (R sourceOutput queue temporary)
      (some (E .restoreState [] [] queue [] ((sourceOutput.map outputAlphabet).reverse ++ temporary) []))
      (sourceOutput.length + 1) := by
  induction sourceOutput generalizing temporary with
  | nil => exact ⟨⟨1, gatherState_nil_step tm inputAlphabet outputAlphabet default _ _⟩, le_refl _⟩
  | cons head sourceOutput ih =>
    let htail := ih (outputAlphabet head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      gatherState_cons_step, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def initialize_run (word : List (ListSymbol A)) (stateWord : List B) :
    EvalsToInTime (M).step (initList M (ProductMachine.encode word stateWord))
      (some (E .collect [] [] word [] [] stateWord)) (2 * (word.length + stateWord.length) + 4) := by
  have hlist : EvalsToInTime (M).step (initList M (ProductMachine.encode word stateWord))
      (some (E .scanState (stateWord.map .right) word.reverse [] [] [] [])) (word.length + 1) := by
    simpa only [init_eq_cfg, ProductMachine.encode, List.append_nil] using
      scanList_run tm inputAlphabet outputAlphabet default word (stateWord.map .right) [] [] [] [] []
  have hstate : EvalsToInTime (M).step (E .scanState (stateWord.map .right) word.reverse [] [] [] [])
      (some (E .restoreList [] word.reverse [] [] stateWord.reverse [])) (stateWord.length + 1) := by
    simpa only [List.append_nil] using
      scanState_run tm inputAlphabet outputAlphabet default stateWord word.reverse [] [] [] []
  have hlistRestore : EvalsToInTime (M).step (E .restoreList [] word.reverse [] [] stateWord.reverse [])
      (some (E .restoreState [] [] word [] stateWord.reverse [])) (word.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreList_run tm inputAlphabet outputAlphabet default word.reverse [] [] stateWord.reverse []
  have hstateRestore : EvalsToInTime (M).step (E .restoreState [] [] word [] stateWord.reverse [])
      (some (E .collect [] [] word [] [] stateWord)) (stateWord.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreState_run tm inputAlphabet outputAlphabet default word [] stateWord.reverse []
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hlist hstate
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hlistRestore
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hstateRestore
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

omit [Fintype A] [Fintype B] in
theorem fillSource (source : ∀ k, List (tm.Γ k)) (queue : List (ListSymbol A)) :
    FramedEmbedding.fill (sourceStacks tm A B) source
      (joinedStacks tm (fun _ => []) [] [] queue [] [] []) =
      joinedStacks tm source [] [] queue [] [] [] := by
  funext k
  cases k with
  | inl k =>
    have h := FramedEmbedding.fill_index (sourceStacks tm A B) source
      (joinedStacks tm (fun _ => []) [] [] queue [] [] []) k
    change FramedEmbedding.fill (sourceStacks tm A B) source
      (joinedStacks tm (fun _ => []) [] [] queue [] [] []) (Sum.inl k) = (source k).map id at h
    simpa only [List.map_id, joinedStacks] using h
  | inr k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    cases k <;> rfl

theorem lifted_initial (sourceInput : List (tm.Γ tm.k₀)) (queue : List (ListSymbol A)) :
    FramedEmbedding.liftCfg (sourceStacks tm A B) (sourceState tm A B) Sum.inl (.inr .gatherState)
      (joinedStacks tm (fun _ => []) [] [] queue [] [] []) (initList tm sourceInput) =
      C (.inl tm.main) sourceInput queue [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (initList tm sourceInput).stk _ = _
    rw [fillSource, MachineEmbedding.initList_stk_update]
    rfl

theorem lifted_halt (sourceOutput : List (tm.Γ tm.k₁)) (queue : List (ListSymbol A)) :
    FramedEmbedding.liftCfg (sourceStacks tm A B) (sourceState tm A B) Sum.inl (.inr .gatherState)
      (joinedStacks tm (fun _ => []) [] [] queue [] [] []) (haltList tm sourceOutput) =
      R sourceOutput queue [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (haltList tm sourceOutput).stk _ = _
    rw [fillSource, MachineEmbedding.haltList_stk_update]
    rfl

noncomputable def source_run (sourceInput : List (tm.Γ tm.k₀)) (sourceOutput : List (tm.Γ tm.k₁))
    (queue : List (ListSymbol A)) (time : ℕ)
    (h : TM2OutputsInTime tm sourceInput (some sourceOutput) time) :
    EvalsToInTime (M).step (C (.inl tm.main) sourceInput queue [] [] [])
      (some (R sourceOutput queue [])) time := by
  have hr := FramedEmbedding.run (sourceStacks tm A B) (sourceState tm A B)
    Sum.inl (.inr .gatherState) tm.m (program tm inputAlphabet outputAlphabet default) (fun _ => rfl)
    (joinedStacks tm (fun _ => []) [] [] queue [] [] []) _ _ _ h
  rw [lifted_initial, lifted_halt] at hr
  exact hr

end ImpDichotomy.Complexity.FoldMachine

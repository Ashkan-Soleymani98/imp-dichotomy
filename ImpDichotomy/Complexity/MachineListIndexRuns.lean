import ImpDichotomy.Complexity.MachineListIndexSteps

namespace ImpDichotomy.Complexity.ListIndexMachine

open Turing Computability MachineComposition

variable {A : Type} [Fintype A]

local notation "M" => computer (A := A)
local notation "C" => cfg (A := A)

def scanList_run (word : List (FoldMachine.ListSymbol A)) (rest : List (InputSymbol A))
    (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    EvalsToInTime (M).step
      (C (.inr .scanList) [] [] (word.map .left ++ .separator :: rest) reversedList queue [] temporary [])
      (some (C (.inr .scanCounter) [] [] rest (word.reverse ++ reversedList) queue [] temporary []))
      (word.length + 1) := by
  induction word generalizing reversedList with
  | nil => exact ⟨⟨1, scanList_separator_step _ _ _ _⟩, le_refl _⟩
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

def scanCounter_run (counter : Bits) (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    EvalsToInTime (M).step (C (.inr .scanCounter) [] [] (counter.map .right) reversedList queue [] temporary [])
      (some (C (.inr .restoreList) [] [] [] reversedList queue [] (counter.reverse ++ temporary) []))
      (counter.length + 1) := by
  induction counter generalizing temporary with
  | nil => exact ⟨⟨1, scanCounter_nil_step _ _ _⟩, le_refl _⟩
  | cons head counter ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      scanCounter_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreList_run (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    EvalsToInTime (M).step (C (.inr .restoreList) [] [] [] reversedList queue [] temporary [])
      (some (C (.inr .restoreInitialCounter) [] [] [] [] (reversedList.reverse ++ queue) [] temporary []))
      (reversedList.length + 1) := by
  induction reversedList generalizing queue with
  | nil => exact ⟨⟨1, restoreList_nil_step _ _⟩, le_refl _⟩
  | cons head reversedList ih =>
    let htail := ih (head :: queue)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreList_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreInitialCounter_run (counter temporary : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .restoreInitialCounter) [] counter [] [] queue [] temporary [])
      (some (C (.inr .check) [] (temporary.reverse ++ counter) [] [] queue [] [] []))
      (temporary.length + 1) := by
  induction temporary generalizing counter with
  | nil => exact ⟨⟨1, restoreInitialCounter_nil_step _ _⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (head :: counter)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreInitialCounter_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def skip_run (word : List A) (queue : List (FoldMachine.ListSymbol A)) (counter : Bits) :
    EvalsToInTime (M).step
      (C (.inr .skip) [] counter [] [] (word.map .data ++ .separator :: queue) [] [] [])
      (some (C (.inr .prepareCounter) [] counter [] [] queue [] [] [])) (word.length + 1) := by
  induction word with
  | nil => exact ⟨⟨1, skip_separator_step _ _⟩, le_refl _⟩
  | cons head word ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, List.cons_append, skip_data_step] using ih.evals_in_steps

def drainCounter_run (counter temporary : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .drainCounter) [.separator, .bit true] counter [] [] queue [] temporary [])
      (some (C (.inr .restoreCounter) [.separator, .bit true] [] [] [] queue []
        (counter.reverse ++ temporary) [])) (counter.length + 1) := by
  induction counter generalizing temporary with
  | nil => exact ⟨⟨1, drainCounter_nil_step _ _⟩, le_refl _⟩
  | cons head counter ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      drainCounter_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreCounter_run (sourceInput : List PairSymbol) (temporary : Bits)
    (queue : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .restoreCounter) sourceInput [] [] [] queue [] temporary [])
      (some (C (.inl .collect) (temporary.reverse.map .bit ++ sourceInput) [] [] [] queue [] [] []))
      (temporary.length + 1) := by
  induction temporary generalizing sourceInput with
  | nil => exact ⟨⟨1, restoreCounter_nil_step _ _⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (.bit head :: sourceInput)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreCounter_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def collectFound_run (word : List A) (queue found : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .collectFound) [] [] [] [] (word.map .data ++ .separator :: queue) found [] [])
      (some (C (.inr .cleanupSuffix) [] [] [] [] queue ((word.map .data).reverse ++ found) [] []))
      (word.length + 1) := by
  induction word generalizing found with
  | nil => exact ⟨⟨1, collectFound_separator_step _ _⟩, le_refl _⟩
  | cons head word ih =>
    let htail := ih (.data head :: found)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      List.cons_append, collectFound_data_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def cleanupSuffix_run (queue found : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .cleanupSuffix) [] [] [] [] queue found [] [])
      (some (C (.inr .reverseFound) [] [] [] [] [] found [] [])) (queue.length + 1) := by
  induction queue with
  | nil => exact ⟨⟨1, cleanupSuffix_nil_step _⟩, le_refl _⟩
  | cons head queue ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, cleanupSuffix_cons_step] using ih.evals_in_steps

def reverseFound_run (found : List (FoldMachine.ListSymbol A)) (output : List (FiniteFilterMachine.Symbol A)) :
    EvalsToInTime (M).step (C (.inr .reverseFound) [] [] [] [] [] found [] output)
      (some (haltList M (.success :: found.reverse.map foundLetter ++ output))) (found.length + 1) := by
  induction found generalizing output with
  | nil => exact ⟨⟨1, reverseFound_nil_step _⟩, le_refl _⟩
  | cons head found ih =>
    let htail := ih (foundLetter head :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, reverseFound_cons_step,
      List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def clearNone_run (counter : Bits) :
    EvalsToInTime (M).step (C (.inr .clearNone) [] counter [] [] [] [] [] [])
      (some (haltList M [.failure])) (counter.length + 1) := by
  induction counter with
  | nil => exact ⟨⟨1, clearNone_nil_step⟩, le_refl _⟩
  | cons head counter ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, clearNone_cons_step] using ih.evals_in_steps

def initialize_run (word : List (FoldMachine.ListSymbol A)) (counter : Bits) :
    EvalsToInTime (M).step (initList M (ProductMachine.encode word counter))
      (some (C (.inr .check) [] counter [] [] word [] [] [])) (2 * (word.length + counter.length) + 4) := by
  have hl : EvalsToInTime (M).step (initList M (ProductMachine.encode word counter))
      (some (C (.inr .scanCounter) [] [] (counter.map .right) word.reverse [] [] [] [])) (word.length + 1) := by
    simpa only [init_eq_cfg, ProductMachine.encode, List.append_nil] using
      scanList_run word (counter.map .right) [] [] []
  have hc : EvalsToInTime (M).step
      (C (.inr .scanCounter) [] [] (counter.map .right) word.reverse [] [] [] [])
      (some (C (.inr .restoreList) [] [] [] word.reverse [] [] counter.reverse [])) (counter.length + 1) := by
    simpa only [List.append_nil] using scanCounter_run counter word.reverse [] []
  have hrl : EvalsToInTime (M).step (C (.inr .restoreList) [] [] [] word.reverse [] [] counter.reverse [])
      (some (C (.inr .restoreInitialCounter) [] [] [] [] word [] counter.reverse [])) (word.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreList_run word.reverse [] counter.reverse
  have hrc : EvalsToInTime (M).step (C (.inr .restoreInitialCounter) [] [] [] [] word [] counter.reverse [])
      (some (C (.inr .check) [] counter [] [] word [] [] [])) (counter.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreInitialCounter_run [] counter.reverse word
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hl hc
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hrl
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hrc
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

def found_run (word : List A) (queue : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .collectFound) [] [] [] [] (word.map .data ++ .separator :: queue) [] [] [])
      (some (haltList M (.success :: word.map .letter))) (2 * word.length + queue.length + 3) := by
  have hc : EvalsToInTime (M).step
      (C (.inr .collectFound) [] [] [] [] (word.map .data ++ .separator :: queue) [] [] [])
      (some (C (.inr .cleanupSuffix) [] [] [] [] queue (word.map .data).reverse [] [])) (word.length + 1) := by
    simpa only [List.append_nil] using collectFound_run word queue []
  have hq := cleanupSuffix_run queue (word.map .data).reverse
  have hr : EvalsToInTime (M).step (C (.inr .reverseFound) [] [] [] [] [] (word.map .data).reverse [] [])
      (some (haltList M (.success :: word.map .letter))) (word.length + 1) := by
    simpa [List.map_map, foundLetter, Function.comp_def] using reverseFound_run (word.map .data).reverse []
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hc hq
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hr
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

end ImpDichotomy.Complexity.ListIndexMachine

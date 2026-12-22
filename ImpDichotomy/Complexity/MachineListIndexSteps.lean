import ImpDichotomy.Complexity.MachineListIndexProgram

namespace ImpDichotomy.Complexity.ListIndexMachine

open Turing Computability MachineComposition MachineEmbedding

variable {A : Type} [Fintype A]

local notation "M" => computer (A := A)
local notation "C" => cfg (A := A)

macro "prove_index_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k with
               | inl k => cases k <;> rfl
               | inr k => cases k <;> rfl))

theorem scanList_cons_step (head : FoldMachine.ListSymbol A) (input : List (InputSymbol A))
    (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (C (.inr .scanList) [] [] (.left head :: input) reversedList queue [] temporary []) =
      some (C (.inr .scanList) [] [] input (head :: reversedList) queue [] temporary []) := by prove_index_step

theorem scanList_separator_step (input : List (InputSymbol A)) (reversedList queue : List (FoldMachine.ListSymbol A))
    (temporary : Bits) :
    (M).step (C (.inr .scanList) [] [] (.separator :: input) reversedList queue [] temporary []) =
      some (C (.inr .scanCounter) [] [] input reversedList queue [] temporary []) := by prove_index_step

theorem scanCounter_cons_step (head : Bool) (input : List (InputSymbol A))
    (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (C (.inr .scanCounter) [] [] (.right head :: input) reversedList queue [] temporary []) =
      some (C (.inr .scanCounter) [] [] input reversedList queue [] (head :: temporary) []) := by prove_index_step

theorem scanCounter_nil_step (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (C (.inr .scanCounter) [] [] [] reversedList queue [] temporary []) =
      some (C (.inr .restoreList) [] [] [] reversedList queue [] temporary []) := by prove_index_step

theorem restoreList_cons_step (head : FoldMachine.ListSymbol A)
    (reversedList queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (C (.inr .restoreList) [] [] [] (head :: reversedList) queue [] temporary []) =
      some (C (.inr .restoreList) [] [] [] reversedList (head :: queue) [] temporary []) := by prove_index_step

theorem restoreList_nil_step (queue : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (C (.inr .restoreList) [] [] [] [] queue [] temporary []) =
      some (C (.inr .restoreInitialCounter) [] [] [] [] queue [] temporary []) := by prove_index_step

theorem restoreInitialCounter_cons_step (head : Bool) (counter temporary : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .restoreInitialCounter) [] counter [] [] queue [] (head :: temporary) []) =
      some (C (.inr .restoreInitialCounter) [] (head :: counter) [] [] queue [] temporary []) := by prove_index_step

theorem restoreInitialCounter_nil_step (counter : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .restoreInitialCounter) [] counter [] [] queue [] [] []) =
      some (C (.inr .check) [] counter [] [] queue [] [] []) := by prove_index_step

theorem check_nil_step (counter : Bits) :
    (M).step (C (.inr .check) [] counter [] [] [] [] [] []) =
      some (C (.inr .clearNone) [] counter [] [] [] [] [] []) := by prove_index_step

theorem check_zero_step (head : FoldMachine.ListSymbol A) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .check) [] [] [] [] (head :: queue) [] [] []) =
      some (C (.inr .collectFound) [] [] [] [] (head :: queue) [] [] []) := by prove_index_step

theorem check_positive_step (head : FoldMachine.ListSymbol A) (queue : List (FoldMachine.ListSymbol A))
    (bit : Bool) (counter : Bits) :
    (M).step (C (.inr .check) [] (bit :: counter) [] [] (head :: queue) [] [] []) =
      some (C (.inr .skip) [] (bit :: counter) [] [] (head :: queue) [] [] []) := by prove_index_step

theorem skip_data_step (head : A) (queue : List (FoldMachine.ListSymbol A)) (counter : Bits) :
    (M).step (C (.inr .skip) [] counter [] [] (.data head :: queue) [] [] []) =
      some (C (.inr .skip) [] counter [] [] queue [] [] []) := by prove_index_step

theorem skip_separator_step (queue : List (FoldMachine.ListSymbol A)) (counter : Bits) :
    (M).step (C (.inr .skip) [] counter [] [] (.separator :: queue) [] [] []) =
      some (C (.inr .prepareCounter) [] counter [] [] queue [] [] []) := by prove_index_step

theorem prepareCounter_step (queue : List (FoldMachine.ListSymbol A)) (counter : Bits) :
    (M).step (C (.inr .prepareCounter) [] counter [] [] queue [] [] []) =
      some (C (.inr .drainCounter) [.separator, .bit true] counter [] [] queue [] [] []) := by prove_index_step

theorem drainCounter_cons_step (head : Bool) (counter temporary : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .drainCounter) [.separator, .bit true] (head :: counter) [] [] queue [] temporary []) =
      some (C (.inr .drainCounter) [.separator, .bit true] counter [] [] queue [] (head :: temporary) []) := by
  prove_index_step

theorem drainCounter_nil_step (temporary : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .drainCounter) [.separator, .bit true] [] [] [] queue [] temporary []) =
      some (C (.inr .restoreCounter) [.separator, .bit true] [] [] [] queue [] temporary []) := by prove_index_step

theorem restoreCounter_cons_step (head : Bool) (sourceInput : List PairSymbol) (temporary : Bits)
    (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .restoreCounter) sourceInput [] [] [] queue [] (head :: temporary) []) =
      some (C (.inr .restoreCounter) (.bit head :: sourceInput) [] [] [] queue [] temporary []) := by prove_index_step

theorem restoreCounter_nil_step (sourceInput : List PairSymbol) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .restoreCounter) sourceInput [] [] [] queue [] [] []) =
      some (C (.inl .collect) sourceInput [] [] [] queue [] [] []) := by prove_index_step

theorem collectFound_data_step (head : A) (queue found : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .collectFound) [] [] [] [] (.data head :: queue) found [] []) =
      some (C (.inr .collectFound) [] [] [] [] queue (.data head :: found) [] []) := by prove_index_step

theorem collectFound_separator_step (queue found : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .collectFound) [] [] [] [] (.separator :: queue) found [] []) =
      some (C (.inr .cleanupSuffix) [] [] [] [] queue found [] []) := by prove_index_step

theorem cleanupSuffix_cons_step (head : FoldMachine.ListSymbol A) (queue found : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .cleanupSuffix) [] [] [] [] (head :: queue) found [] []) =
      some (C (.inr .cleanupSuffix) [] [] [] [] queue found [] []) := by prove_index_step

theorem cleanupSuffix_nil_step (found : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .cleanupSuffix) [] [] [] [] [] found [] []) =
      some (C (.inr .reverseFound) [] [] [] [] [] found [] []) := by prove_index_step

theorem reverseFound_cons_step (head : FoldMachine.ListSymbol A) (found : List (FoldMachine.ListSymbol A))
    (output : List (FiniteFilterMachine.Symbol A)) :
    (M).step (C (.inr .reverseFound) [] [] [] [] [] (head :: found) [] output) =
      some (C (.inr .reverseFound) [] [] [] [] [] found [] (foundLetter head :: output)) := by prove_index_step

theorem reverseFound_nil_step (output : List (FiniteFilterMachine.Symbol A)) :
    (M).step (C (.inr .reverseFound) [] [] [] [] [] [] [] output) =
      some (haltList M (.success :: output)) := by prove_index_step

theorem clearNone_cons_step (head : Bool) (counter : Bits) :
    (M).step (C (.inr .clearNone) [] (head :: counter) [] [] [] [] [] []) =
      some (C (.inr .clearNone) [] counter [] [] [] [] [] []) := by prove_index_step

theorem clearNone_nil_step :
    (M).step (C (.inr .clearNone) [] [] [] [] [] [] [] []) =
      some (haltList M [.failure]) := by prove_index_step

end ImpDichotomy.Complexity.ListIndexMachine

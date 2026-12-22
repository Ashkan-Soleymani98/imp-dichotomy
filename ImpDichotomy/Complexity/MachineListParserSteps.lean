import ImpDichotomy.Complexity.MachineListParserProgram

namespace ImpDichotomy.Complexity.ListParserMachine

open Turing Computability MachineComposition MachineEmbedding PrefixParserMachine

variable {A : Type} [Fintype A]
variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ ResultSymbol A)

local notation "M" => computer tm inputAlphabet outputAlphabet
local notation "I" => inputCfg tm inputAlphabet outputAlphabet
local notation "O" => outputCfg tm inputAlphabet outputAlphabet
local notation "E" => emptyCfg tm inputAlphabet outputAlphabet

-- One unfolding basis is shared by the source-input, source-output and empty
-- constructor cases below; individual cases need different subsets of it.
set_option linter.unusedSimpArgs false

macro "simp_parser" : tactic =>
  `(tactic| simp_all [computer, program, inputCfg, outputCfg, emptyCfg, cfg, joinedStacks,
    inputStacks, outputStacks, go, initial, TM2.stepAux, isSuccess, isElement, elementLetter,
    suffixBit, frameToken])

macro "prove_parser_step_at" index:term : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · simp_parser
             · simp_parser
             · funext k; cases k with
               | inl k =>
                 by_cases hk : k = $index
                 · subst k; simp_parser
                 · simp_parser
               | inr k => cases k <;> simp_parser))

macro "prove_parser_empty_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · simp_parser
             · simp_parser
             · funext k; cases k with
               | inl k => simp_parser
               | inr k => cases k <;> simp_parser))

theorem init_eq_cfg (input : Bits) :
    initList M (input.map inputAlphabet.symm) = I (.inr .flag) input [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = tm.k₀
      · subst k; simp [computer, inputCfg, cfg, joinedStacks, inputStacks, initList]
      · simp [computer, inputCfg, cfg, joinedStacks, inputStacks, initList, hk]
    | inr k => cases k <;> rfl

theorem flag_true_step (input : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (I (.inr .flag) (true :: input) accumulator [] []) =
      some (I (.inl tm.main) input accumulator [] []) := by prove_parser_step_at tm.k₀

theorem flag_false_step (input : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (I (.inr .flag) (false :: input) accumulator [] []) =
      some (I (.inr .drainFinalSuffix) input accumulator [] []) := by prove_parser_step_at tm.k₀

theorem flag_nil_step (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (I (.inr .flag) [] accumulator [] []) = some (E .fail accumulator [] []) := by
  prove_parser_step_at tm.k₀

theorem inspect_failure_step (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (O .inspect [.failure] accumulator [] []) = some (E .fail accumulator [] []) := by
  prove_parser_step_at tm.k₁

theorem inspect_success_step (rest : List (ResultSymbol A)) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (O .inspect (.success :: rest) accumulator [] []) = some (O .element rest accumulator [] []) := by
  prove_parser_step_at tm.k₁

theorem element_cons_step (head : A) (rest : List (ResultSymbol A)) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (O .element (.letter (.left head) :: rest) accumulator [] []) =
      some (O .element rest (.data head :: accumulator) [] []) := by prove_parser_step_at tm.k₁

theorem element_separator_step (rest : List (ResultSymbol A)) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (O .element (.letter .separator :: rest) accumulator [] []) =
      some (O .suffix rest (.separator :: accumulator) [] []) := by prove_parser_step_at tm.k₁

theorem suffix_cons_step (head : Bool) (rest : List (ResultSymbol A))
    (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (O .suffix (.letter (.right head) :: rest) accumulator temporary []) =
      some (O .suffix rest accumulator (head :: temporary) []) := by prove_parser_step_at tm.k₁

theorem suffix_nil_step (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (O .suffix [] accumulator temporary []) = some (I (.inr .restoreInput) [] accumulator temporary []) := by
  prove_parser_step_at tm.k₁

theorem restoreInput_cons_step (head : Bool) (input temporary : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (I (.inr .restoreInput) input accumulator (head :: temporary) []) =
      some (I (.inr .restoreInput) (head :: input) accumulator temporary []) := by prove_parser_step_at tm.k₀

theorem restoreInput_nil_step (input : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (I (.inr .restoreInput) input accumulator [] []) = some (I (.inr .flag) input accumulator [] []) := by
  prove_parser_step_at tm.k₀

theorem drainFinalSuffix_cons_step (head : Bool) (input temporary : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (I (.inr .drainFinalSuffix) (head :: input) accumulator temporary []) =
      some (I (.inr .drainFinalSuffix) input accumulator (head :: temporary) []) := by prove_parser_step_at tm.k₀

theorem drainFinalSuffix_nil_step (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits) :
    (M).step (I (.inr .drainFinalSuffix) [] accumulator temporary []) =
      some (E .restoreFinalSuffix accumulator temporary []) := by prove_parser_step_at tm.k₀

theorem restoreFinalSuffix_cons_step (head : Bool) (temporary : Bits)
    (accumulator : List (FoldMachine.ListSymbol A)) (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    (M).step (E .restoreFinalSuffix accumulator (head :: temporary) output) =
      some (E .restoreFinalSuffix accumulator temporary (.letter (.right head) :: output)) := by prove_parser_empty_step

theorem restoreFinalSuffix_nil_step (accumulator : List (FoldMachine.ListSymbol A))
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    (M).step (E .restoreFinalSuffix accumulator [] output) =
      some (E .finishList accumulator [] (.letter .separator :: output)) := by prove_parser_empty_step

theorem finishList_cons_step (head : FoldMachine.ListSymbol A) (accumulator : List (FoldMachine.ListSymbol A))
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    (M).step (E .finishList (head :: accumulator) [] output) =
      some (E .finishList accumulator [] (.letter (.left head) :: output)) := by
  cases head <;> prove_parser_empty_step

theorem finishList_nil_step (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    (M).step (E .finishList [] [] output) = some (haltList M (.success :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl

theorem fail_cons_step (head : FoldMachine.ListSymbol A) (accumulator : List (FoldMachine.ListSymbol A)) :
    (M).step (E .fail (head :: accumulator) [] []) = some (E .fail accumulator [] []) := by prove_parser_empty_step

theorem fail_nil_step :
    (M).step (E .fail [] [] []) = some (haltList M [.failure]) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl

end ImpDichotomy.Complexity.ListParserMachine

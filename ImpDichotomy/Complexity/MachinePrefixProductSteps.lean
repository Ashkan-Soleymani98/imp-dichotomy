import ImpDichotomy.Complexity.MachinePrefixProductProgram

namespace ImpDichotomy.Complexity.ProductParserMachine

open Turing Computability MachineComposition MachineEmbedding PrefixParserMachine

variable {A B : Type} [Fintype A] [Fintype B]
variable (a b : FinTM2) (inputA : a.Γ a.k₀ ≃ Bool) (outputA : a.Γ a.k₁ ≃ ResultSymbol A)
variable (inputB : b.Γ b.k₀ ≃ Bool) (outputB : b.Γ b.k₁ ≃ ResultSymbol B)

local notation "M" => computer a b inputA outputA inputB outputB
local notation "F" => firstOutputCfg a b inputA outputA inputB outputB
local notation "S" => secondOutputCfg a b inputA outputA inputB outputB
local notation "I" => secondInputCfg a b inputA outputA inputB outputB
local notation "E" => emptyCfg a b inputA outputA inputB outputB

-- The common unfolding basis serves several distinct source-stack cases.
set_option linter.unusedSimpArgs false

macro "simp_product_parser" : tactic =>
  `(tactic| simp_all [computer, program, firstInputCfg, firstOutputCfg, secondInputCfg,
    secondOutputCfg, emptyCfg, cfg, joinedStacks, ListParserMachine.inputStacks,
    ListParserMachine.outputStacks, go, initial, TM2.stepAux, isSuccess, isElement,
    suffixBit, firstLetter, secondLetter, haltList])

macro "prove_product_first" index:term : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · simp_product_parser
             · simp_product_parser
             · funext k; cases k with
               | inl k =>
                 by_cases hk : k = $index
                 · subst k; simp_product_parser
                 · simp_product_parser
               | inr k => cases k with
                 | inl k => simp_product_parser
                 | inr k => cases k <;> simp_product_parser))

macro "prove_product_second" index:term : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · simp_product_parser
             · simp_product_parser
             · funext k; cases k with
               | inl k => simp_product_parser
               | inr k => cases k with
                 | inl k =>
                   by_cases hk : k = $index
                   · subst k; simp_product_parser
                   · simp_product_parser
                 | inr k => cases k <;> simp_product_parser))

macro "prove_product_empty" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · simp_product_parser
             · simp_product_parser
             · funext k; cases k with
               | inl k => simp_product_parser
               | inr k => cases k with
                 | inl k => simp_product_parser
                 | inr k => cases k <;> simp_product_parser))

theorem init_eq_cfg (input : Bits) :
    initList M (input.map inputA.symm) = firstInputCfg a b inputA outputA inputB outputB input := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = a.k₀
      · subst k; simp [computer, firstInputCfg, cfg, joinedStacks, ListParserMachine.inputStacks, initList]
      · simp [computer, firstInputCfg, cfg, joinedStacks, ListParserMachine.inputStacks, initList, hk]
    | inr k => cases k with
      | inl k => rfl
      | inr k => cases k <;> rfl

theorem firstInspect_failure_step :
    (M).step (F .firstInspect [.failure] [] []) = some (E .fail [] [] [] []) := by
  prove_product_first a.k₁

theorem firstInspect_success_step (word : List (ResultSymbol A)) :
    (M).step (F .firstInspect (.success :: word) [] []) = some (F .firstValue word [] []) := by
  prove_product_first a.k₁

theorem firstValue_cons_step (x : A) (word accumulator : List (ResultSymbol A)) :
    (M).step (F .firstValue (.letter (.left x) :: word) accumulator []) =
      some (F .firstValue word (.letter (.left x) :: accumulator) []) := by prove_product_first a.k₁

theorem firstValue_separator_step (word accumulator : List (ResultSymbol A)) :
    (M).step (F .firstValue (.letter .separator :: word) accumulator []) =
      some (F .firstSuffix word accumulator []) := by prove_product_first a.k₁

theorem firstSuffix_cons_step (head : Bool) (word accumulator : List (ResultSymbol A)) (temporary : Bits) :
    (M).step (F .firstSuffix (.letter (.right head) :: word) accumulator temporary) =
      some (F .firstSuffix word accumulator (head :: temporary)) := by prove_product_first a.k₁

theorem firstSuffix_nil_step (accumulator : List (ResultSymbol A)) (temporary : Bits) :
    (M).step (F .firstSuffix [] accumulator temporary) =
      some (I (.inr (.inr .restoreSecond)) [] accumulator temporary) := by prove_product_first a.k₁

theorem restoreSecond_cons_step (head : Bool) (input temporary : Bits) (first : List (ResultSymbol A)) :
    (M).step (I (.inr (.inr .restoreSecond)) input first (head :: temporary)) =
      some (I (.inr (.inr .restoreSecond)) (head :: input) first temporary) := by prove_product_second b.k₀

theorem restoreSecond_nil_step (input : Bits) (first : List (ResultSymbol A)) :
    (M).step (I (.inr (.inr .restoreSecond)) input first []) =
      some (I (.inr (.inl b.main)) input first []) := by prove_product_second b.k₀

theorem secondInspect_failure_step (first : List (ResultSymbol A)) :
    (M).step (S .secondInspect [.failure] first [] []) = some (E .fail first [] [] []) := by
  prove_product_second b.k₁

theorem secondInspect_success_step (word : List (ResultSymbol B)) (first : List (ResultSymbol A)) :
    (M).step (S .secondInspect (.success :: word) first [] []) = some (S .secondValue word first [] []) := by
  prove_product_second b.k₁

theorem secondValue_cons_step (x : B) (word second : List (ResultSymbol B)) (first : List (ResultSymbol A)) :
    (M).step (S .secondValue (.letter (.left x) :: word) first second []) =
      some (S .secondValue word first (.letter (.left x) :: second) []) := by prove_product_second b.k₁

theorem secondValue_separator_step (word second : List (ResultSymbol B)) (first : List (ResultSymbol A)) :
    (M).step (S .secondValue (.letter .separator :: word) first second []) =
      some (S .secondSuffix word first second []) := by prove_product_second b.k₁

theorem secondSuffix_cons_step (head : Bool) (word second : List (ResultSymbol B))
    (first : List (ResultSymbol A)) (temporary : Bits) :
    (M).step (S .secondSuffix (.letter (.right head) :: word) first second temporary) =
      some (S .secondSuffix word first second (head :: temporary)) := by prove_product_second b.k₁

theorem secondSuffix_nil_step (first : List (ResultSymbol A)) (second : List (ResultSymbol B)) (temporary : Bits) :
    (M).step (S .secondSuffix [] first second temporary) =
      some (E .restoreSuffix first second temporary []) := by prove_product_second b.k₁

theorem restoreSuffix_cons_step (head : Bool) (temporary : Bits) (first : List (ResultSymbol A))
    (second : List (ResultSymbol B)) (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (M).step (E .restoreSuffix first second (head :: temporary) output) =
      some (E .restoreSuffix first second temporary (.letter (.right head) :: output)) := by prove_product_empty

theorem restoreSuffix_nil_step (first : List (ResultSymbol A)) (second : List (ResultSymbol B))
    (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (M).step (E .restoreSuffix first second [] output) =
      some (E .flushSecond first second [] (.letter .separator :: output)) := by prove_product_empty

theorem flushSecond_cons_step (head : ResultSymbol B) (second : List (ResultSymbol B))
    (first : List (ResultSymbol A)) (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (M).step (E .flushSecond first (head :: second) [] output) =
      some (E .flushSecond first second [] (secondLetter (some head) :: output)) := by prove_product_empty

theorem flushSecond_nil_step (first : List (ResultSymbol A)) (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (M).step (E .flushSecond first [] [] output) =
      some (E .flushFirst first [] [] (.letter (.left .separator) :: output)) := by prove_product_empty

theorem flushFirst_cons_step (head : ResultSymbol A) (first : List (ResultSymbol A))
    (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (M).step (E .flushFirst (head :: first) [] [] output) =
      some (E .flushFirst first [] [] (firstLetter (some head) :: output)) := by prove_product_empty

theorem flushFirst_nil_step (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (M).step (E .flushFirst [] [] [] output) = some (haltList M (.success :: output)) := by prove_product_empty

theorem fail_cons_step (head : ResultSymbol A) (first : List (ResultSymbol A)) :
    (M).step (E .fail (head :: first) [] [] []) = some (E .fail first [] [] []) := by prove_product_empty

theorem fail_nil_step : (M).step (E .fail [] [] [] []) = some (haltList M [.failure]) := by prove_product_empty

end ImpDichotomy.Complexity.ProductParserMachine

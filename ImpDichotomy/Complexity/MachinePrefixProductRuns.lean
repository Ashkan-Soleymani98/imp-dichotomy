import ImpDichotomy.Complexity.MachinePrefixProductSteps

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

def firstValue_run (word : List A) (rest first : List (ResultSymbol A)) :
    EvalsToInTime (M).step
      (F .firstValue (word.map (fun x => .letter (.left x)) ++ .letter .separator :: rest) first [])
      (some (F .firstSuffix rest ((word.map (fun x => .letter (.left x))).reverse ++ first) []))
      (word.length + 1) := by
  induction word generalizing first with
  | nil => exact ⟨⟨1, firstValue_separator_step a b inputA outputA inputB outputB _ _⟩, le_refl _⟩
  | cons x word ih =>
    let ht := ih (.letter (.left x) :: first)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      List.cons_append, firstValue_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ht.evals_in_steps

def firstSuffix_run (suffix temporary : Bits) (first : List (ResultSymbol A)) :
    EvalsToInTime (M).step (F .firstSuffix (suffix.map (fun x => .letter (.right x))) first temporary)
      (some (I (.inr (.inr .restoreSecond)) [] first (suffix.reverse ++ temporary))) (suffix.length + 1) := by
  induction suffix generalizing temporary with
  | nil => exact ⟨⟨1, firstSuffix_nil_step a b inputA outputA inputB outputB _ _⟩, le_refl _⟩
  | cons x suffix ih =>
    let ht := ih (x :: temporary)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      firstSuffix_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def restoreSecond_run (input temporary : Bits) (first : List (ResultSymbol A)) :
    EvalsToInTime (M).step (I (.inr (.inr .restoreSecond)) input first temporary)
      (some (I (.inr (.inl b.main)) (temporary.reverse ++ input) first [])) (temporary.length + 1) := by
  induction temporary generalizing input with
  | nil => exact ⟨⟨1, restoreSecond_nil_step a b inputA outputA inputB outputB _ _⟩, le_refl _⟩
  | cons x temporary ih =>
    let ht := ih (x :: input)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreSecond_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def secondValue_run (word : List B) (rest second : List (ResultSymbol B)) (first : List (ResultSymbol A)) :
    EvalsToInTime (M).step
      (S .secondValue (word.map (fun x => .letter (.left x)) ++ .letter .separator :: rest) first second [])
      (some (S .secondSuffix rest first ((word.map (fun x => .letter (.left x))).reverse ++ second) []))
      (word.length + 1) := by
  induction word generalizing second with
  | nil => exact ⟨⟨1, secondValue_separator_step a b inputA outputA inputB outputB _ _ _⟩, le_refl _⟩
  | cons x word ih =>
    let ht := ih (.letter (.left x) :: second)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      List.cons_append, secondValue_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ht.evals_in_steps

def secondSuffix_run (suffix temporary : Bits) (first : List (ResultSymbol A)) (second : List (ResultSymbol B)) :
    EvalsToInTime (M).step (S .secondSuffix (suffix.map (fun x => .letter (.right x))) first second temporary)
      (some (E .restoreSuffix first second (suffix.reverse ++ temporary) [])) (suffix.length + 1) := by
  induction suffix generalizing temporary with
  | nil => exact ⟨⟨1, secondSuffix_nil_step a b inputA outputA inputB outputB _ _ _⟩, le_refl _⟩
  | cons x suffix ih =>
    let ht := ih (x :: temporary)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      secondSuffix_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def restoreSuffix_run (temporary : Bits) (first : List (ResultSymbol A)) (second : List (ResultSymbol B))
    (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    EvalsToInTime (M).step (E .restoreSuffix first second temporary output)
      (some (E .flushSecond first second []
        (.letter .separator :: temporary.reverse.map (fun x => .letter (.right x)) ++ output)))
      (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, restoreSuffix_nil_step a b inputA outputA inputB outputB _ _ _⟩, le_refl _⟩
  | cons x temporary ih =>
    let ht := ih (.letter (.right x) :: output)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreSuffix_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def flushSecond_run (second : List (ResultSymbol B)) (first : List (ResultSymbol A))
    (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    EvalsToInTime (M).step (E .flushSecond first second [] output)
      (some (E .flushFirst first [] []
        (.letter (.left .separator) :: second.reverse.map (fun x => secondLetter (some x)) ++ output)))
      (second.length + 1) := by
  induction second generalizing output with
  | nil => exact ⟨⟨1, flushSecond_nil_step a b inputA outputA inputB outputB _ _⟩, le_refl _⟩
  | cons x second ih =>
    let ht := ih (secondLetter (some x) :: output)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      flushSecond_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def flushFirst_run (first : List (ResultSymbol A)) (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    EvalsToInTime (M).step (E .flushFirst first [] [] output)
      (some (haltList M (.success :: first.reverse.map (fun x => firstLetter (some x)) ++ output)))
      (first.length + 1) := by
  induction first generalizing output with
  | nil => exact ⟨⟨1, flushFirst_nil_step a b inputA outputA inputB outputB _⟩, le_refl _⟩
  | cons x first ih =>
    let ht := ih (firstLetter (some x) :: output)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      flushFirst_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def fail_run (first : List (ResultSymbol A)) :
    EvalsToInTime (M).step (E .fail first [] [] []) (some (haltList M [.failure])) (first.length + 1) := by
  induction first with
  | nil => exact ⟨⟨1, fail_nil_step a b inputA outputA inputB outputB⟩, le_refl _⟩
  | cons x first ih =>
    refine ⟨⟨ih.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ih.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, fail_cons_step] using ih.evals_in_steps

def parsedFirst_run (word : List A) (suffix : Bits) :
    EvalsToInTime (M).step (F .firstInspect
      (.success :: word.map (fun x => .letter (.left x)) ++ .letter .separator :: suffix.map (fun x => .letter (.right x))) [] [])
      (some (I (.inr (.inl b.main)) suffix (word.map (fun x => .letter (.left x))).reverse []))
      (word.length + 2 * suffix.length + 4) := by
  have hi : EvalsToInTime (M).step (F .firstInspect
      (.success :: word.map (fun x => .letter (.left x)) ++ .letter .separator :: suffix.map (fun x => .letter (.right x))) [] [])
      (some (F .firstValue (word.map (fun x => .letter (.left x)) ++ .letter .separator :: suffix.map (fun x => .letter (.right x))) [] [])) 1 :=
    ⟨⟨1, firstInspect_success_step a b inputA outputA inputB outputB _⟩, le_refl _⟩
  have hv := firstValue_run a b inputA outputA inputB outputB word (suffix.map (fun x => .letter (.right x))) []
  have hs := firstSuffix_run a b inputA outputA inputB outputB suffix [] (word.map (fun x => .letter (.left x))).reverse
  have hr := restoreSecond_run a b inputA outputA inputB outputB [] suffix.reverse (word.map (fun x => .letter (.left x))).reverse
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hv hs hr
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hi hv
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hs
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hr
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

def parsedSecond_run (wordA : List A) (wordB : List B) (suffix : Bits) :
    EvalsToInTime (M).step (S .secondInspect
      (.success :: wordB.map (fun x => .letter (.left x)) ++ .letter .separator :: suffix.map (fun x => .letter (.right x)))
      (wordA.map (fun x => .letter (.left x))).reverse [] [])
      (some (haltList M (.success :: wordA.map (fun x => .letter (.left (.left x))) ++
        .letter (.left .separator) :: wordB.map (fun x => .letter (.left (.right x))) ++
        .letter .separator :: suffix.map (fun x => .letter (.right x)))))
      (wordA.length + 2 * wordB.length + 2 * suffix.length + 6) := by
  have hi : EvalsToInTime (M).step (S .secondInspect
      (.success :: wordB.map (fun x => .letter (.left x)) ++ .letter .separator :: suffix.map (fun x => .letter (.right x)))
      (wordA.map (fun x => .letter (.left x))).reverse [] [])
      (some (S .secondValue (wordB.map (fun x => .letter (.left x)) ++ .letter .separator :: suffix.map (fun x => .letter (.right x)))
        (wordA.map (fun x => .letter (.left x))).reverse [] [])) 1 :=
    ⟨⟨1, secondInspect_success_step a b inputA outputA inputB outputB _ _⟩, le_refl _⟩
  have hv := secondValue_run a b inputA outputA inputB outputB wordB (suffix.map (fun x => .letter (.right x))) []
    (wordA.map (fun x => .letter (.left x))).reverse
  have hs := secondSuffix_run a b inputA outputA inputB outputB suffix []
    (wordA.map (fun x => .letter (.left x))).reverse (wordB.map (fun x => .letter (.left x))).reverse
  have hr := restoreSuffix_run a b inputA outputA inputB outputB suffix.reverse
    (wordA.map (fun x => .letter (.left x))).reverse (wordB.map (fun x => .letter (.left x))).reverse []
  have hb := flushSecond_run a b inputA outputA inputB outputB (wordB.map (fun x => .letter (.left x))).reverse
    (wordA.map (fun x => .letter (.left x))).reverse (.letter .separator :: suffix.map (fun x => .letter (.right x)))
  have ha := flushFirst_run a b inputA outputA inputB outputB (wordA.map (fun x => .letter (.left x))).reverse
    (.letter (.left .separator) :: wordB.map (fun x => .letter (.left (.right x))) ++
      .letter .separator :: suffix.map (fun x => .letter (.right x)))
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_map,
    List.map_map, Function.comp_def, firstLetter, secondLetter] at hv hs hr hb ha
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hi hv
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hs
  have h3 := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hr
  have h4 := EvalsToInTime.trans (M).step _ _ _ _ _ h3 hb
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h4 ha
  simp only [List.append_assoc, List.cons_append] at h ⊢
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

end ImpDichotomy.Complexity.ProductParserMachine

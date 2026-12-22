import ImpDichotomy.Complexity.MachineListParserSteps

namespace ImpDichotomy.Complexity.ListParserMachine

open Turing Computability MachineComposition MachineEmbedding PrefixParserMachine

variable {A : Type} [Fintype A]
variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ ResultSymbol A)

local notation "M" => computer tm inputAlphabet outputAlphabet
local notation "I" => inputCfg tm inputAlphabet outputAlphabet
local notation "O" => outputCfg tm inputAlphabet outputAlphabet
local notation "E" => emptyCfg tm inputAlphabet outputAlphabet

def element_run (word : List A) (rest : List (ResultSymbol A))
    (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (O .element
        (word.map (fun a => .letter (.left a)) ++ .letter .separator :: rest) accumulator [] [])
      (some (O .suffix rest (.separator :: (word.map .data).reverse ++ accumulator) [] []))
      (word.length + 1) := by
  induction word generalizing accumulator with
  | nil => exact ⟨⟨1, element_separator_step tm inputAlphabet outputAlphabet _ _⟩, le_refl _⟩
  | cons head word ih =>
    let htail := ih (.data head :: accumulator)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      List.cons_append, element_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def suffix_run (suffix temporary : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (O .suffix (suffix.map (fun b => .letter (.right b))) accumulator temporary [])
      (some (I (.inr .restoreInput) [] accumulator (suffix.reverse ++ temporary) []))
      (suffix.length + 1) := by
  induction suffix generalizing temporary with
  | nil => exact ⟨⟨1, suffix_nil_step tm inputAlphabet outputAlphabet _ _⟩, le_refl _⟩
  | cons head suffix ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
      suffix_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreInput_run (input temporary : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (I (.inr .restoreInput) input accumulator temporary [])
      (some (I (.inr .flag) (temporary.reverse ++ input) accumulator [] [])) (temporary.length + 1) := by
  induction temporary generalizing input with
  | nil => exact ⟨⟨1, restoreInput_nil_step tm inputAlphabet outputAlphabet _ _⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (head :: input)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreInput_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def drainFinalSuffix_run (input temporary : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (I (.inr .drainFinalSuffix) input accumulator temporary [])
      (some (E .restoreFinalSuffix accumulator (input.reverse ++ temporary) [])) (input.length + 1) := by
  induction input generalizing temporary with
  | nil => exact ⟨⟨1, drainFinalSuffix_nil_step tm inputAlphabet outputAlphabet _ _⟩, le_refl _⟩
  | cons head input ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      drainFinalSuffix_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restoreFinalSuffix_run (temporary : Bits) (accumulator : List (FoldMachine.ListSymbol A))
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    EvalsToInTime (M).step (E .restoreFinalSuffix accumulator temporary output)
      (some (E .finishList accumulator []
        (.letter .separator :: temporary.reverse.map (fun b => .letter (.right b)) ++ output)))
      (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, restoreFinalSuffix_nil_step tm inputAlphabet outputAlphabet _ _⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (.letter (.right head) :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreFinalSuffix_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def finishList_run (accumulator : List (FoldMachine.ListSymbol A))
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    EvalsToInTime (M).step (E .finishList accumulator [] output)
      (some (haltList M (.success :: accumulator.reverse.map (fun a => .letter (.left a)) ++ output)))
      (accumulator.length + 1) := by
  induction accumulator generalizing output with
  | nil => exact ⟨⟨1, finishList_nil_step tm inputAlphabet outputAlphabet _⟩, le_refl _⟩
  | cons head accumulator ih =>
    let htail := ih (.letter (.left head) :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      finishList_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def fail_run (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (E .fail accumulator [] [])
      (some (haltList M [.failure])) (accumulator.length + 1) := by
  induction accumulator with
  | nil => exact ⟨⟨1, fail_nil_step tm inputAlphabet outputAlphabet⟩, le_refl _⟩
  | cons head accumulator ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, fail_cons_step] using ih.evals_in_steps

def close_run (suffix : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (I (.inr .drainFinalSuffix) suffix accumulator [] [])
      (some (haltList M (.success :: accumulator.reverse.map (fun a => .letter (.left a)) ++
        .letter .separator :: suffix.map (fun b => .letter (.right b)))))
      (2 * suffix.length + accumulator.length + 3) := by
  have hd : EvalsToInTime (M).step (I (.inr .drainFinalSuffix) suffix accumulator [] [])
      (some (E .restoreFinalSuffix accumulator suffix.reverse [])) (suffix.length + 1) := by
    simpa only [List.append_nil] using drainFinalSuffix_run tm inputAlphabet outputAlphabet suffix [] accumulator
  have hr : EvalsToInTime (M).step (E .restoreFinalSuffix accumulator suffix.reverse [])
      (some (E .finishList accumulator [] (.letter .separator :: suffix.map (fun b => .letter (.right b)))))
      (suffix.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreFinalSuffix_run tm inputAlphabet outputAlphabet suffix.reverse accumulator []
  have hf := finishList_run tm inputAlphabet outputAlphabet accumulator
    (.letter .separator :: suffix.map (fun b => .letter (.right b)))
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hd hr
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hf
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

def parsedElement_run (value : List A) (suffix : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (O .inspect
        (.success :: value.map (fun a => .letter (.left a)) ++ .letter .separator :: suffix.map (fun b => .letter (.right b)))
        accumulator [] [])
      (some (I (.inr .flag) suffix (.separator :: (value.map .data).reverse ++ accumulator) [] []))
      (value.length + 2 * suffix.length + 4) := by
  have hi : EvalsToInTime (M).step (O .inspect
        (.success :: value.map (fun a => .letter (.left a)) ++ .letter .separator :: suffix.map (fun b => .letter (.right b)))
        accumulator [] [])
      (some (O .element
        (value.map (fun a => .letter (.left a)) ++ .letter .separator :: suffix.map (fun b => .letter (.right b)))
        accumulator [] [])) 1 :=
    ⟨⟨1, inspect_success_step tm inputAlphabet outputAlphabet _ _⟩, le_refl _⟩
  have he := element_run tm inputAlphabet outputAlphabet value (suffix.map (fun b => .letter (.right b))) accumulator
  have hs : EvalsToInTime (M).step
      (O .suffix (suffix.map (fun b => .letter (.right b))) (.separator :: (value.map .data).reverse ++ accumulator) [] [])
      (some (I (.inr .restoreInput) [] (.separator :: (value.map .data).reverse ++ accumulator) suffix.reverse []))
      (suffix.length + 1) := by
    simpa only [List.append_nil] using suffix_run tm inputAlphabet outputAlphabet suffix []
      (.separator :: (value.map .data).reverse ++ accumulator)
  have hr : EvalsToInTime (M).step
      (I (.inr .restoreInput) [] (.separator :: (value.map .data).reverse ++ accumulator) suffix.reverse [])
      (some (I (.inr .flag) suffix (.separator :: (value.map .data).reverse ++ accumulator) [] []))
      (suffix.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreInput_run tm inputAlphabet outputAlphabet [] suffix.reverse (.separator :: (value.map .data).reverse ++ accumulator)
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hi he
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hs
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hr
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

def parsedFailure_run (accumulator : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (O .inspect [.failure] accumulator [] [])
      (some (haltList M [.failure])) (accumulator.length + 2) := by
  have hi : EvalsToInTime (M).step (O .inspect [.failure] accumulator [] [])
      (some (E .fail accumulator [] [])) 1 :=
    ⟨⟨1, inspect_failure_step tm inputAlphabet outputAlphabet accumulator⟩, le_refl _⟩
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ hi (fail_run tm inputAlphabet outputAlphabet accumulator)
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

omit [Fintype A] in
theorem fillSource (source : ∀ k, List (tm.Γ k)) (accumulator : List (FoldMachine.ListSymbol A)) :
    FramedEmbedding.fill (sourceStacks tm A) source (joinedStacks tm (fun _ => []) accumulator [] []) =
      joinedStacks tm source accumulator [] [] := by
  funext k
  cases k with
  | inl k =>
    have h := FramedEmbedding.fill_index (sourceStacks tm A) source
      (joinedStacks tm (fun _ => []) accumulator [] []) k
    change FramedEmbedding.fill (sourceStacks tm A) source
      (joinedStacks tm (fun _ => []) accumulator [] []) (Sum.inl k) = (source k).map id at h
    simpa only [List.map_id, joinedStacks] using h
  | inr k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    cases k <;> rfl

theorem lifted_initial (input : Bits) (accumulator : List (FoldMachine.ListSymbol A)) :
    FramedEmbedding.liftCfg (sourceStacks tm A) (sourceState tm A) Sum.inl (.inr .inspect)
      (joinedStacks tm (fun _ => []) accumulator [] []) (initList tm (input.map inputAlphabet.symm)) =
      I (.inl tm.main) input accumulator [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (initList tm (input.map inputAlphabet.symm)).stk _ = _
    rw [fillSource, MachineEmbedding.initList_stk_update]
    rfl

theorem lifted_halt (sourceOutput : List (ResultSymbol A)) (accumulator : List (FoldMachine.ListSymbol A)) :
    FramedEmbedding.liftCfg (sourceStacks tm A) (sourceState tm A) Sum.inl (.inr .inspect)
      (joinedStacks tm (fun _ => []) accumulator [] []) (haltList tm (sourceOutput.map outputAlphabet.symm)) =
      O .inspect sourceOutput accumulator [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (haltList tm (sourceOutput.map outputAlphabet.symm)).stk _ = _
    rw [fillSource, MachineEmbedding.haltList_stk_update]
    rfl

noncomputable def source_run (input : Bits) (sourceOutput : List (ResultSymbol A))
    (accumulator : List (FoldMachine.ListSymbol A)) (time : ℕ)
    (hsource : TM2OutputsInTime tm (input.map inputAlphabet.symm) (some (sourceOutput.map outputAlphabet.symm)) time) :
    EvalsToInTime (M).step (I (.inl tm.main) input accumulator [] [])
      (some (O .inspect sourceOutput accumulator [] [])) time := by
  have h := FramedEmbedding.run (sourceStacks tm A) (sourceState tm A) Sum.inl (.inr .inspect)
    tm.m (program tm inputAlphabet outputAlphabet) (fun _ => rfl)
    (joinedStacks tm (fun _ => []) accumulator [] []) _ _ _ hsource
  rw [lifted_initial, lifted_halt] at h
  exact h

end ImpDichotomy.Complexity.ListParserMachine

import ImpDichotomy.Complexity.MachinePrefixProductRuns

namespace ImpDichotomy.Complexity.ProductParserMachine

open Turing Computability MachineComposition MachineEmbedding PrefixParserMachine

variable {A B : Type} [Fintype A] [Fintype B]
variable (a b : FinTM2) (inputA : a.Γ a.k₀ ≃ Bool) (outputA : a.Γ a.k₁ ≃ ResultSymbol A)
variable (inputB : b.Γ b.k₀ ≃ Bool) (outputB : b.Γ b.k₁ ≃ ResultSymbol B)

local notation "M" => computer a b inputA outputA inputB outputB

omit [Fintype A] [Fintype B] in
theorem fillFirst (source : ∀ k, List (a.Γ k)) (first : List (ResultSymbol A)) :
    FramedEmbedding.fill (stacksFirst a b A B) source
      (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) =
      joinedStacks a b source (fun _ => []) first [] [] [] := by
  funext k
  cases k with
  | inl k =>
    have h := FramedEmbedding.fill_index (stacksFirst a b A B) source
      (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) k
    change FramedEmbedding.fill (stacksFirst a b A B) source
      (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) (.inl k) = (source k).map id at h
    simpa only [List.map_id, joinedStacks] using h
  | inr k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl

omit [Fintype A] [Fintype B] in
theorem fillSecond (source : ∀ k, List (b.Γ k)) (first : List (ResultSymbol A)) :
    FramedEmbedding.fill (stacksSecond a b A B) source
      (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) =
      joinedStacks a b (fun _ => []) source first [] [] [] := by
  funext k
  cases k with
  | inl k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    rfl
  | inr k => cases k with
    | inl k =>
      have h := FramedEmbedding.fill_index (stacksSecond a b A B) source
        (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) k
      change FramedEmbedding.fill (stacksSecond a b A B) source
        (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) (.inr (.inl k)) = (source k).map id at h
      simpa only [List.map_id, joinedStacks] using h
    | inr k =>
      rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
      cases k <;> rfl

theorem lifted_first_initial (input : Bits) :
    FramedEmbedding.liftCfg (stacksFirst a b A B) (stateFirst a b A B) Sum.inl
      (.inr (.inr .firstInspect))
      (joinedStacks a b (fun _ => []) (fun _ => []) [] [] [] [])
      (initList a (input.map inputA.symm)) = firstInputCfg a b inputA outputA inputB outputB input := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ _ _ = _
    rw [fillFirst, MachineEmbedding.initList_stk_update]
    rfl

theorem lifted_first_halt (word : List (ResultSymbol A)) :
    FramedEmbedding.liftCfg (stacksFirst a b A B) (stateFirst a b A B) Sum.inl
      (.inr (.inr .firstInspect))
      (joinedStacks a b (fun _ => []) (fun _ => []) [] [] [] [])
      (haltList a (word.map outputA.symm)) = firstOutputCfg a b inputA outputA inputB outputB .firstInspect word [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ _ _ = _
    rw [fillFirst, MachineEmbedding.haltList_stk_update]
    rfl

theorem lifted_second_initial (input : Bits) (first : List (ResultSymbol A)) :
    FramedEmbedding.liftCfg (stacksSecond a b A B) (stateSecond a b A B) (fun x => .inr (.inl x))
      (.inr (.inr .secondInspect))
      (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] [])
      (initList b (input.map inputB.symm)) =
      secondInputCfg a b inputA outputA inputB outputB (.inr (.inl b.main)) input first [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ _ _ = _
    rw [fillSecond, MachineEmbedding.initList_stk_update]
    rfl

theorem lifted_second_halt (word : List (ResultSymbol B)) (first : List (ResultSymbol A)) :
    FramedEmbedding.liftCfg (stacksSecond a b A B) (stateSecond a b A B) (fun x => .inr (.inl x))
      (.inr (.inr .secondInspect))
      (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] [])
      (haltList b (word.map outputB.symm)) =
      secondOutputCfg a b inputA outputA inputB outputB .secondInspect word first [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ _ _ = _
    rw [fillSecond, MachineEmbedding.haltList_stk_update]
    rfl

noncomputable def first_run (input : Bits) (word : List (ResultSymbol A)) (time : ℕ)
    (h : TM2OutputsInTime a (input.map inputA.symm) (some (word.map outputA.symm)) time) :
    EvalsToInTime (M).step (firstInputCfg a b inputA outputA inputB outputB input)
      (some (firstOutputCfg a b inputA outputA inputB outputB .firstInspect word [] [])) time := by
  have hr := FramedEmbedding.run (stacksFirst a b A B) (stateFirst a b A B) Sum.inl
    (.inr (.inr .firstInspect)) a.m (program a b inputA outputA inputB outputB) (fun _ => rfl)
    (joinedStacks a b (fun _ => []) (fun _ => []) [] [] [] []) _ _ _ h
  rw [lifted_first_initial, lifted_first_halt] at hr
  exact hr

noncomputable def second_run (input : Bits) (word : List (ResultSymbol B)) (first : List (ResultSymbol A)) (time : ℕ)
    (h : TM2OutputsInTime b (input.map inputB.symm) (some (word.map outputB.symm)) time) :
    EvalsToInTime (M).step (secondInputCfg a b inputA outputA inputB outputB (.inr (.inl b.main)) input first [])
      (some (secondOutputCfg a b inputA outputA inputB outputB .secondInspect word first [] [])) time := by
  have hr := FramedEmbedding.run (stacksSecond a b A B) (stateSecond a b A B) (fun x => .inr (.inl x))
    (.inr (.inr .secondInspect)) b.m (program a b inputA outputA inputB outputB) (fun _ => rfl)
    (joinedStacks a b (fun _ => []) (fun _ => []) first [] [] []) _ _ _ h
  rw [lifted_second_initial, lifted_second_halt] at hr
  exact hr

end ImpDichotomy.Complexity.ProductParserMachine

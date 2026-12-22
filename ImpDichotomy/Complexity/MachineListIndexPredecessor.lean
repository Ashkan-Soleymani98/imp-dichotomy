import ImpDichotomy.Complexity.MachineListIndexRuns

namespace ImpDichotomy.Complexity.ListIndexMachine

open Turing Computability MachineComposition MachineEmbedding

variable {A : Type} [Fintype A]

local notation "M" => computer (A := A)
local notation "C" => cfg (A := A)

omit [Fintype A] in
theorem fillSource (source : ∀ k, List (NatSubtractMachine.alphabet k))
    (queue : List (FoldMachine.ListSymbol A)) :
    FramedEmbedding.fill (sourceStacks A) source
      (joinedStacks (fun _ => []) [] [] queue [] [] []) =
      joinedStacks source [] [] queue [] [] [] := by
  funext k
  cases k with
  | inl k =>
    have h := FramedEmbedding.fill_index (sourceStacks A) source
      (joinedStacks (fun _ => []) [] [] queue [] [] []) k
    change FramedEmbedding.fill (sourceStacks A) source
      (joinedStacks (fun _ => []) [] [] queue [] [] []) (Sum.inl k) = (source k).map id at h
    simpa only [List.map_id, joinedStacks] using h
  | inr k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    cases k <;> rfl

theorem lifted_initial (input : List PairSymbol) (queue : List (FoldMachine.ListSymbol A)) :
    FramedEmbedding.liftCfg (sourceStacks A) (sourceState A) Sum.inl (.inr .check)
      (joinedStacks (fun _ => []) [] [] queue [] [] []) (initList (NatSubtractMachine.computer false) input) =
      C (.inl .collect) input [] [] [] queue [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (initList (NatSubtractMachine.computer false) input).stk _ = _
    rw [fillSource]
    funext k; cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k <;> rfl

theorem lifted_halt (counter : Bits) (queue : List (FoldMachine.ListSymbol A)) :
    FramedEmbedding.liftCfg (sourceStacks A) (sourceState A) Sum.inl (.inr .check)
      (joinedStacks (fun _ => []) [] [] queue [] [] []) (haltList (NatSubtractMachine.computer false) counter) =
      C (.inr .check) [] counter [] [] queue [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (haltList (NatSubtractMachine.computer false) counter).stk _ = _
    rw [fillSource]
    funext k; cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k <;> rfl

noncomputable def source_run (input : List PairSymbol) (counter : Bits)
    (queue : List (FoldMachine.ListSymbol A)) (time : ℕ)
    (hsource : TM2OutputsInTime (NatSubtractMachine.computer false) input (some counter) time) :
    EvalsToInTime (M).step (C (.inl .collect) input [] [] [] queue [] [] [])
      (some (C (.inr .check) [] counter [] [] queue [] [] [])) time := by
  have h := FramedEmbedding.run (sourceStacks A) (sourceState A) Sum.inl (.inr .check)
    (NatSubtractMachine.computer false).m (program (A := A)) (fun _ => rfl)
    (joinedStacks (fun _ => []) [] [] queue [] [] []) _ _ _ hsource
  rw [lifted_initial, lifted_halt] at h
  exact h

theorem encodeNat_one : encodeNat 1 = [true] := by simp [encodeNat, encodeNum, encodePosNum]

noncomputable def predecessor_source_run (n : ℕ) (queue : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step
      (C (.inl .collect) ((encodeNat (n + 1)).map .bit ++ [.separator, .bit true]) [] [] [] queue [] [] [])
      (some (C (.inr .check) [] (encodeNat n) [] [] queue [] [] []))
      (6 * (encodeNat (n + 1)).length + 14) := by
  have h := NatSubtractMachine.computer_outputs false (encodeNat (n + 1)) (encodeNat 1)
  rw [NatSubtractMachine.finishOutput_subtract, NatSubtractMachine.truncatedSubtract_encodeNat] at h
  have hsource : TM2OutputsInTime (NatSubtractMachine.computer false)
      ((encodeNat (n + 1)).map .bit ++ [.separator, .bit true]) (some (encodeNat n))
      (6 * (encodeNat (n + 1)).length + 14) := by
    simpa [encodeNat_one, Nat.mul_add] using h
  exact source_run _ _ queue _ hsource

noncomputable def decrement_run (n : ℕ) (queue : List (FoldMachine.ListSymbol A)) :
    EvalsToInTime (M).step (C (.inr .prepareCounter) [] (encodeNat (n + 1)) [] [] queue [] [] [])
      (some (C (.inr .check) [] (encodeNat n) [] [] queue [] [] []))
      (8 * (encodeNat (n + 1)).length + 17) := by
  have hp : EvalsToInTime (M).step
      (C (.inr .prepareCounter) [] (encodeNat (n + 1)) [] [] queue [] [] [])
      (some (C (.inr .drainCounter) [.separator, .bit true] (encodeNat (n + 1)) [] [] queue [] [] [])) 1 :=
    ⟨⟨1, prepareCounter_step queue _⟩, le_refl _⟩
  have hd : EvalsToInTime (M).step
      (C (.inr .drainCounter) [.separator, .bit true] (encodeNat (n + 1)) [] [] queue [] [] [])
      (some (C (.inr .restoreCounter) [.separator, .bit true] [] [] [] queue [] (encodeNat (n + 1)).reverse []))
      ((encodeNat (n + 1)).length + 1) := by
    simpa only [List.append_nil] using drainCounter_run (encodeNat (n + 1)) [] queue
  have hr : EvalsToInTime (M).step
      (C (.inr .restoreCounter) [.separator, .bit true] [] [] [] queue [] (encodeNat (n + 1)).reverse [])
      (some (C (.inl .collect) ((encodeNat (n + 1)).map .bit ++ [.separator, .bit true]) [] [] [] queue [] [] []))
      ((encodeNat (n + 1)).length + 1) := by
    simpa only [List.reverse_reverse, List.length_reverse] using
      restoreCounter_run [.separator, .bit true] (encodeNat (n + 1)).reverse queue
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hp hd
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hr
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h2 (predecessor_source_run n queue)
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

end ImpDichotomy.Complexity.ListIndexMachine

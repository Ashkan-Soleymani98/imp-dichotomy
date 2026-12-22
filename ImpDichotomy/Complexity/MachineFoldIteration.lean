import ImpDichotomy.Complexity.MachineFoldRuns

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition

variable {A B : Type} [Fintype A] [Fintype B]
variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ ProductMachine.Symbol A B)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ B) (default : B)

local notation "M" => computer tm inputAlphabet outputAlphabet default
local notation "E" => emptyCfg tm inputAlphabet outputAlphabet default
local notation "C" => callCfg tm inputAlphabet outputAlphabet default
local notation "R" => resultCfg tm inputAlphabet outputAlphabet default

noncomputable def iteration_run (item : List A) (stateWord : List B)
    (sourceOutput : List (tm.Γ tm.k₁)) (queue : List (ListSymbol A)) (time : ℕ)
    (hsource : TM2OutputsInTime tm ((ProductMachine.encode item stateWord).map inputAlphabet.symm)
      (some sourceOutput) time) :
    EvalsToInTime (M).step
      (E .collect [] [] (item.map .data ++ .separator :: queue) [] [] stateWord)
      (some (E .collect [] [] queue [] [] (sourceOutput.map outputAlphabet)))
      (2 * item.length + 2 * stateWord.length + 2 * sourceOutput.length + time + 6) := by
  have hcollect : EvalsToInTime (M).step
      (E .collect [] [] (item.map .data ++ .separator :: queue) [] [] stateWord)
      (some (E .drainState [] [] queue (item.map .data).reverse [] stateWord)) (item.length + 1) := by
    simpa only [List.append_nil] using collect_run tm inputAlphabet outputAlphabet default item queue [] stateWord
  have hdrain : EvalsToInTime (M).step
      (E .drainState [] [] queue (item.map .data).reverse [] stateWord)
      (some (C (.inr .restoreRight) [] queue (item.map .data).reverse stateWord.reverse []))
      (stateWord.length + 1) := by
    simpa only [List.append_nil] using
      drainState_run tm inputAlphabet outputAlphabet default queue (item.map .data).reverse [] stateWord
  have hright : EvalsToInTime (M).step
      (C (.inr .restoreRight) [] queue (item.map .data).reverse stateWord.reverse [])
      (some (C (.inr .restoreLeft)
        (inputAlphabet.symm .separator :: stateWord.map (fun b => inputAlphabet.symm (.right b)))
        queue (item.map .data).reverse [] [])) (stateWord.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreRight_run tm inputAlphabet outputAlphabet default [] queue (item.map .data).reverse stateWord.reverse
  have hleft : EvalsToInTime (M).step
      (C (.inr .restoreLeft)
        (inputAlphabet.symm .separator :: stateWord.map (fun b => inputAlphabet.symm (.right b)))
        queue (item.map .data).reverse [] [])
      (some (C (.inl tm.main) ((ProductMachine.encode item stateWord).map inputAlphabet.symm) queue [] [] []))
      (item.length + 1) := by
    have hword : ((item.map ListSymbol.data).reverse).reverse.map
        (fun a => inputAlphabet.symm (argumentLetter a)) ++
        (inputAlphabet.symm .separator :: stateWord.map (fun b => inputAlphabet.symm (.right b))) =
        (ProductMachine.encode item stateWord).map inputAlphabet.symm := by
      simp [ProductMachine.encode, List.map_map, argumentLetter, Function.comp_def]
    have h := restoreLeft_run tm inputAlphabet outputAlphabet default
      (inputAlphabet.symm .separator :: stateWord.map (fun b => inputAlphabet.symm (.right b)))
      queue (item.map .data).reverse
    rw [hword] at h
    simpa only [List.length_reverse, List.length_map] using h
  have hcall := source_run tm inputAlphabet outputAlphabet default
    ((ProductMachine.encode item stateWord).map inputAlphabet.symm) sourceOutput queue time hsource
  have hgather : EvalsToInTime (M).step (R sourceOutput queue [])
      (some (E .restoreState [] [] queue [] (sourceOutput.map outputAlphabet).reverse []))
      (sourceOutput.length + 1) := by
    simpa only [List.append_nil] using gatherState_run tm inputAlphabet outputAlphabet default sourceOutput queue []
  have hrestore : EvalsToInTime (M).step
      (E .restoreState [] [] queue [] (sourceOutput.map outputAlphabet).reverse [])
      (some (E .collect [] [] queue [] [] (sourceOutput.map outputAlphabet))) (sourceOutput.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] using
      restoreState_run tm inputAlphabet outputAlphabet default queue [] (sourceOutput.map outputAlphabet).reverse []
  have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hcollect hdrain
  have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hright
  have h3 := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hleft
  have h4 := EvalsToInTime.trans (M).step _ _ _ _ _ h3 hcall
  have h5 := EvalsToInTime.trans (M).step _ _ _ _ _ h4 hgather
  have h := EvalsToInTime.trans (M).step _ _ _ _ _ h5 hrestore
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

noncomputable def typed_iteration_run {X S : Type} (eX : FinEncoding X) (eS : FinEncoding S)
    (step : X × S → S) (hf : TM2ComputableInPolyTime (ProductMachine.encoding eX eS) eS step)
    (default : eS.Γ) (item : X) (s : S) (queue : List (ListSymbol eX.Γ)) :
    letI := eX.ΓFin
    letI := eS.ΓFin
    EvalsToInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default).step
      (emptyCfg hf.tm hf.inputAlphabet hf.outputAlphabet default .collect [] []
        ((eX.encode item).map .data ++ .separator :: queue) [] [] (eS.encode s))
      (some (emptyCfg hf.tm hf.inputAlphabet hf.outputAlphabet default .collect [] [] queue [] []
        (eS.encode (step (item, s)))))
      (2 * (eX.encode item).length + 2 * (eS.encode s).length +
        2 * (eS.encode (step (item, s))).length +
        hf.time.eval ((ProductMachine.encoding eX eS).encode (item, s)).length + 6) := by
  letI := eX.ΓFin
  letI := eS.ΓFin
  have h := iteration_run hf.tm hf.inputAlphabet hf.outputAlphabet default
    (eX.encode item) (eS.encode s) ((eS.encode (step (item, s))).map hf.outputAlphabet.symm)
    queue _ (hf.outputsFun (item, s))
  simpa only [List.map_map, Equiv.apply_symm_apply, List.map_id', Function.comp_def,
    List.length_map, ProductMachine.encoding] using h

end ImpDichotomy.Complexity.FoldMachine

import ImpDichotomy.Complexity.MachineFoldProgram

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition MachineEmbedding

variable {A B : Type} [Fintype A] [Fintype B]
variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ ProductMachine.Symbol A B)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ B) (default : B)

macro "prove_fold_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k with
               | inl k => rfl
               | inr k => cases k <;> rfl))

theorem scanList_cons_step (token : ListSymbol A) (input : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .scanList (.left token :: input)
        reversedList queue argument temporary accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .scanList input
        (token :: reversedList) queue argument temporary accumulator) := by prove_fold_step

theorem scanList_separator_step (input : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .scanList (.separator :: input)
        reversedList queue argument temporary accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .scanState input
        reversedList queue argument temporary accumulator) := by prove_fold_step

theorem scanState_cons_step (head : B) (input : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .scanState (.right head :: input)
        reversedList queue argument temporary accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .scanState input
        reversedList queue argument (head :: temporary) accumulator) := by prove_fold_step

theorem scanState_nil_step (reversedList queue argument : List (ListSymbol A))
    (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .scanState []
        reversedList queue argument temporary accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .restoreList []
        reversedList queue argument temporary accumulator) := by prove_fold_step

theorem restoreList_cons_step (head : ListSymbol A) (reversedList queue argument : List (ListSymbol A))
    (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .restoreList []
        (head :: reversedList) queue argument temporary accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .restoreList []
        reversedList (head :: queue) argument temporary accumulator) := by prove_fold_step

theorem restoreList_nil_step (queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .restoreList [] [] queue argument temporary accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .restoreState [] [] queue argument temporary accumulator) := by
  prove_fold_step

theorem restoreState_cons_step (head : B) (queue argument : List (ListSymbol A))
    (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .restoreState [] [] queue argument (head :: temporary) accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .restoreState [] [] queue argument temporary
        (head :: accumulator)) := by prove_fold_step

theorem restoreState_nil_step (queue argument : List (ListSymbol A)) (accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .restoreState [] [] queue argument [] accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .collect [] [] queue argument [] accumulator) := by
  prove_fold_step

theorem collect_data_step (head : A) (queue argument : List (ListSymbol A)) (accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .collect [] [] (.data head :: queue) argument [] accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .collect [] [] queue (.data head :: argument) [] accumulator) := by
  prove_fold_step

theorem collect_separator_step (queue argument : List (ListSymbol A)) (accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .collect [] [] (.separator :: queue) argument [] accumulator) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .drainState [] [] queue argument [] accumulator) := by
  prove_fold_step

theorem collect_nil_step (accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .collect [] [] [] [] [] accumulator) =
      some (haltList (computer tm inputAlphabet outputAlphabet default) accumulator) := by
  prove_fold_step

theorem drainState_cons_step (head : B) (queue argument : List (ListSymbol A))
    (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .drainState [] [] queue argument temporary (head :: accumulator)) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .drainState [] [] queue argument (head :: temporary) accumulator) := by
  prove_fold_step

theorem drainState_nil_step (queue argument : List (ListSymbol A)) (temporary : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (emptyCfg tm inputAlphabet outputAlphabet default .drainState [] [] queue argument temporary []) =
      some (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreRight) [] queue argument temporary []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go]
    | inr k => cases k <;> rfl

theorem restoreRight_cons_step (head : B) (sourceInput : List (tm.Γ tm.k₀))
    (queue argument : List (ListSymbol A)) (temporary : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreRight) sourceInput queue argument (head :: temporary) []) =
      some (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreRight)
        (inputAlphabet.symm (.right head) :: sourceInput) queue argument temporary []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = tm.k₀
      · subst k
        simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go]
      · simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go, hk]
    | inr k => cases k <;> rfl

theorem restoreRight_nil_step (sourceInput : List (tm.Γ tm.k₀)) (queue argument : List (ListSymbol A)) :
    (computer tm inputAlphabet outputAlphabet default).step
      (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreRight) sourceInput queue argument [] []) =
      some (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreLeft)
        (inputAlphabet.symm .separator :: sourceInput) queue argument [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = tm.k₀
      · subst k
        simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go]
      · simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go, hk]
    | inr k => cases k <;> rfl

theorem restoreLeft_cons_step (head : ListSymbol A) (sourceInput : List (tm.Γ tm.k₀))
    (queue argument : List (ListSymbol A)) :
    (computer tm inputAlphabet outputAlphabet default).step
      (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreLeft) sourceInput queue (head :: argument) [] []) =
      some (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreLeft)
        (inputAlphabet.symm (argumentLetter head) :: sourceInput) queue argument [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = tm.k₀
      · subst k
        simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go]
      · simp [computer, program, callCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go, hk]
    | inr k => cases k <;> rfl

theorem restoreLeft_nil_step (sourceInput : List (tm.Γ tm.k₀)) (queue : List (ListSymbol A)) :
    (computer tm inputAlphabet outputAlphabet default).step
      (callCfg tm inputAlphabet outputAlphabet default (.inr .restoreLeft) sourceInput queue [] [] []) =
      some (callCfg tm inputAlphabet outputAlphabet default (.inl tm.main) sourceInput queue [] [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl

theorem gatherState_cons_step (head : tm.Γ tm.k₁) (sourceOutput : List (tm.Γ tm.k₁))
    (queue : List (ListSymbol A)) (temporary : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (resultCfg tm inputAlphabet outputAlphabet default (head :: sourceOutput) queue temporary) =
      some (resultCfg tm inputAlphabet outputAlphabet default sourceOutput queue (outputAlphabet head :: temporary)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go]
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, initial]
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = tm.k₁
      · subst k
        simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go]
      · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, hk]
    | inr k => cases k <;>
        simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go]

theorem gatherState_nil_step (queue : List (ListSymbol A)) (temporary : List B) :
    (computer tm inputAlphabet outputAlphabet default).step
      (resultCfg tm inputAlphabet outputAlphabet default [] queue temporary) =
      some (emptyCfg tm inputAlphabet outputAlphabet default .restoreState [] [] queue [] temporary []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, emptyCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go]
  · simp [computer, program, emptyCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, initial]
  · funext k; cases k with
    | inl k => simp [computer, program, emptyCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go]
    | inr k => cases k <;>
        simp [computer, program, emptyCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go]

end ImpDichotomy.Complexity.FoldMachine

import ImpDichotomy.Complexity.MachineMaintainedImageIteration

set_option maxHeartbeats 0

/-! # Actual terminal decision program with both image-learning branches

Initial quotient equations feed the bounded maintained loop. Acceptance
checks feasibility and full original-fibre coverage at its final store.
The separate semantic assembly must prove retention and sufficient rank
progress under the actual recursive source guards.
-/

namespace ImpDichotomy.Complexity.ImageLearningTerminalMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def state (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :=
  MaintainedImageIterationMachine.run w hm R solve (MaintainedEquationChartMachine.initial w hm R raw)

noncomputable def stateComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (MaintainedImageIterationMachine.encoding (D := D)) (state w hm R solve) :=
  MachineComposition.comp (MaintainedEquationChartMachine.initialComputableInPolyTime w hm R)
    (MaintainedImageIterationMachine.computableInPolyTime w hm R solve hsolve)

noncomputable def finalStore (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :=
  (state w hm R solve raw).2

noncomputable def finalStoreComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (MaintainedEquationChartMachine.encoding (D := D)) (finalStore w hm R solve) :=
  MachineComposition.comp (stateComputableInPolyTime w hm R solve hsolve)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (MaintainedEquationChartMachine.encoding (D := D)))

noncomputable def decision (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  (MaintainedEquationChartMachine.run w hm (finalStore w hm R solve raw)).1 &&
    MaintainedLinearRoundMachine.full w hm solve (finalStore w hm R solve raw)

noncomputable def decisionComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (decision w hm R solve) := by
  have hs := finalStoreComputableInPolyTime w hm R solve hsolve
  have hg := MachineComposition.comp (MachineComposition.comp hs (MaintainedEquationChartMachine.computableInPolyTime w hm))
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  have hf := MachineComposition.comp hs (MaintainedLinearRoundMachine.fullComputableInPolyTime w hm solve hsolve)
  simpa only [decision,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hf) BooleanListMachine.andComputableInPolyTime

theorem state_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    (state w hm R solve raw).2.2=raw :=
  MaintainedImageIterationMachine.fold_reference w hm R solve _ _

theorem decision_eq_true_iff (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    decision w hm R solve raw=true ↔
      (MaintainedEquationChartMachine.run w hm (state w hm R solve raw).2).1=true ∧
        MaintainedLinearRoundMachine.full w hm solve (state w hm R solve raw).2=true := by
  simp only [decision,finalStore,Bool.and_eq_true]

end ImpDichotomy.Complexity.ImageLearningTerminalMachine

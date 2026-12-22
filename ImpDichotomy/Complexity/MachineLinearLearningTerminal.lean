import ImpDichotomy.Complexity.MaintainedLinearIterationCorrectness

/-!
# Initial sparse equations through the actual maintained learning loop

This is the total binary program used by the terminal linear branch. Its
execution certificate assumes only an actual total polynomial smaller-call
program. Acceptance means that the final feasible chart has full tested
coverage. The theorem interpreting this decision as original CSP
satisfiability must additionally prove preservation of original solutions by
learned cuts and the source hyperplane/no-cut alternative.
-/

namespace ImpDichotomy.Complexity.LinearLearningTerminalMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def state (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :=
  MaintainedLinearIterationMachine.run w hm R solve (MaintainedEquationChartMachine.initial w hm R raw)

noncomputable def stateComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (MaintainedLinearIterationMachine.encoding (D := D)) (state w hm R solve) :=
  MachineComposition.comp (MaintainedEquationChartMachine.initialComputableInPolyTime w hm R)
    (MaintainedLinearIterationMachine.computableInPolyTime w hm R solve hsolve)

noncomputable def outcome (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :=
  MaintainedLinearIterationMachine.outcome w hm R solve (MaintainedEquationChartMachine.initial w hm R raw)

noncomputable def outcomeComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (MaintainedLinearRoundMachine.resultEncoding (D := D)) (outcome w hm R solve) :=
  MachineComposition.comp (MaintainedEquationChartMachine.initialComputableInPolyTime w hm R)
    (MaintainedLinearIterationMachine.outcomeComputableInPolyTime w hm R solve hsolve)

noncomputable def decision (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  (outcome w hm R solve raw).1 && (outcome w hm R solve raw).2.1

noncomputable def decisionComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (decision w hm R solve) := by
  let et := ProductMachine.encoding (MaximalCrucialQueryMachine.reportEncoding (D := D)) (MaintainedMixedStepMachine.resultEncoding (D := D))
  have ho := outcomeComputableInPolyTime w hm R solve hsolve
  have hg := MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding finEncodingBoolBool et))
  have hf := MachineComposition.comp (MachineComposition.comp ho
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding finEncodingBoolBool et)))
    (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hf) BooleanListMachine.andComputableInPolyTime

theorem state_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    (state w hm R solve raw).2.2=raw := MaintainedLinearIterationMachine.run_reference w hm R solve _

theorem state_halts {n : ℕ} (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (state w hm R solve raw).1=false :=
  MaintainedLinearIterationMachine.run_halts w hm R solve _
    (fun q=>ActiveLinearCoordinateMachine.columns_nodup_represents w hm q.val P raw hraw)

theorem decision_eq_true_iff (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    decision w hm R solve raw=true ↔
      (MaintainedEquationChartMachine.run w hm (state w hm R solve raw).2).1=true ∧
        MaintainedLinearRoundMachine.full w hm solve (state w hm R solve raw).2=true := by
  simp only [decision,outcome,MaintainedLinearIterationMachine.outcome,MaintainedLinearRoundMachine.run,Bool.and_eq_true]
  rfl

end ImpDichotomy.Complexity.LinearLearningTerminalMachine

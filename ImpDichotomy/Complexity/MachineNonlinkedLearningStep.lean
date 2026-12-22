import ImpDichotomy.Complexity.MachineNonlinkedImageEquations
import ImpDichotomy.Complexity.MachineMaintainedEquationBatch

/-! # Actual full-image nonlinked batch learning and chart regeneration

The represented final query remains separate from the unchanged reference
used by the equation store. Every prime's learned rows are appended at
once, followed by the actual all-prime Gaussian chart compiler.
-/

namespace ImpDichotomy.Complexity.NonlinkedLearningStepMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Store := MaintainedEquationChartMachine.Input (D := D)
abbrev Input := Store (D := D)×ScopedInstanceMachine.Data (D := D)
def encoding := ProductMachine.encoding (MaintainedEquationChartMachine.encoding (D := D))
  (ScopedInstanceMachine.encoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (MaintainedEquationBatchMachine.resultEncoding (D := D))

noncomputable def learned (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :=
  NonlinkedImageEquationMachine.run w hm solve input.2

noncomputable def batchInput (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    MaintainedEquationBatchMachine.Input (D := D) :=
  (input.1,(learned w hm solve input).2)

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :=
  ((learned w hm solve input).1,MaintainedEquationBatchMachine.run w hm (batchInput w hm solve input))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D)) (run w hm solve) := by
  let es := MaintainedEquationChartMachine.encoding (D := D)
  let er := ScopedInstanceMachine.encoding (D := D)
  let ee := NonlinkedImageEquationMachine.rowsEncoding
  have hs := productFirstTotalComputableInPolyTime es er
  have hq := productSecondTotalComputableInPolyTime es er
  have hl := MachineComposition.comp hq (NonlinkedImageEquationMachine.computableInPolyTime w hm solve hsolve)
  have hf := MachineComposition.comp hl (productFirstTotalComputableInPolyTime finEncodingBoolBool ee)
  have he := MachineComposition.comp hl (productSecondTotalComputableInPolyTime finEncodingBoolBool ee)
  have hb := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs he)
    (MaintainedEquationBatchMachine.computableInPolyTime w hm)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hb

theorem reference_unchanged (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    (run w hm solve input).2.1.2=input.1.2 := rfl

theorem rows_appended (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    (run w hm solve input).2.1.1=input.1.1++NonlinkedImageEquationMachine.rows w hm solve input.2 := rfl

end ImpDichotomy.Complexity.NonlinkedLearningStepMachine

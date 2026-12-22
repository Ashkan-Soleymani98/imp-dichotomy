import ImpDichotomy.Complexity.MaintainedEquationRank

/-!
# Actual sparse-cut append and all-prime regeneration round

The current equation store supplies every prime chart. A supplied current
crucial query is tested through those charts. Only an eligible nonzero cut
is appended. Old feasibility, selection, and new feasibility stay separate;
an absent selection does not silently become a global rejection.
-/

namespace ImpDichotomy.Complexity.MaintainedMixedStepMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Store := MaintainedEquationChartMachine.Input (D := D)
abbrev Input := Store (D := D)×ScopedInstanceMachine.Data (D := D)
def encoding := ProductMachine.encoding (MaintainedEquationChartMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding (MaintainedEquationChartMachine.encoding (D := D)) MaintainedEquationChartMachine.resultEncoding))

noncomputable def context (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) : MaintainedMixedCutMachine.Context (D := D) :=
  ((MaintainedEquationChartMachine.charts w hm input.1,input.1.2),input.2)

noncomputable def contextComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) (MaintainedMixedCutMachine.encoding (D := D)) (context w hm) := by
  let es := MaintainedEquationChartMachine.encoding (D := D)
  let eq := ScopedInstanceMachine.encoding (D := D)
  have hs := productFirstTotalComputableInPolyTime es eq
  have href := MachineComposition.comp hs (productSecondTotalComputableInPolyTime MaintainedEquationChartMachine.rowsEncoding eq)
  have hc := MachineComposition.comp hs (MaintainedEquationChartMachine.chartsComputableInPolyTime w hm)
  have hq := productSecondTotalComputableInPolyTime es eq
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc href) hq

noncomputable def cut (w : (Fin m→D)→D) (hm : 2 ≤ m) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Input (D := D)) := MaintainedMixedCutMachine.run w hm solve (context w hm input)

noncomputable def cutComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) MaintainedMixedCutMachine.resultEncoding (cut w hm solve) :=
  MachineComposition.comp (contextComputableInPolyTime w hm) (MaintainedMixedCutMachine.computableInPolyTime w hm solve hsolve)

noncomputable def appendComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (MaintainedEquationChartMachine.encoding (D := D)) IndexedPrimeEquationMachine.equationEncoding)
      (MaintainedEquationChartMachine.encoding (D := D)) (fun input : Store (D := D)×IndexedPrimeEquationMachine.Equation=>
        MaintainedEquationChartMachine.append input.1 input.2) := by
  let er := MaintainedEquationChartMachine.rowsEncoding
  let eq := ScopedInstanceMachine.encoding (D := D)
  let ee := IndexedPrimeEquationMachine.equationEncoding
  have hs := productFirstTotalComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) ee
  have hrows := MachineComposition.comp hs (productFirstTotalComputableInPolyTime er eq)
  have href := MachineComposition.comp hs (productSecondTotalComputableInPolyTime er eq)
  have he := productSecondTotalComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) ee
  have hone := MachineComposition.comp he (FoldMachine.singletonComputableInPolyTime ee)
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hone)
    (FoldMachine.appendComputableInPolyTime ee)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew href

noncomputable def next (w : (Fin m→D)→D) (hm : 2 ≤ m) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Input (D := D)) : Store (D := D) :=
  if (cut w hm solve input).1 then MaintainedEquationChartMachine.append input.1 (cut w hm solve input).2 else input.1

noncomputable def nextComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (MaintainedEquationChartMachine.encoding (D := D)) (next w hm solve) := by
  have hs := productFirstTotalComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
  have hc := cutComputableInPolyTime w hm solve hsolve
  have hf := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool IndexedPrimeEquationMachine.equationEncoding)
  have he := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool IndexedPrimeEquationMachine.equationEncoding)
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs he) appendComputableInPolyTime
  exact ConditionalMachine.branchComputableInPolyTime _ (MaintainedEquationChartMachine.encoding (D := D)) ProductMachine.Symbol.separator hf ha hs

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Input (D := D)) :=
  ((MaintainedEquationChartMachine.run w hm input.1).1,((cut w hm solve input).1,
    (next w hm solve input,MaintainedEquationChartMachine.run w hm (next w hm solve input))))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D)) (run w hm solve) := by
  have hs := productFirstTotalComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
  have ho := MachineComposition.comp hs (MaintainedEquationChartMachine.computableInPolyTime w hm)
  have hold := MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  have hc := cutComputableInPolyTime w hm solve hsolve
  have hf := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool IndexedPrimeEquationMachine.equationEncoding)
  have hn := nextComputableInPolyTime w hm solve hsolve
  have hg := MachineComposition.comp hn (MaintainedEquationChartMachine.computableInPolyTime w hm)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hold
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hg))

theorem next_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Input (D := D)) : (next w hm solve input).2=input.1.2 := by
  unfold next
  split <;> rfl

theorem next_of_selected (w : (Fin m→D)→D) (hm : 2 ≤ m) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Input (D := D)) (h : (cut w hm solve input).1=true) :
    next w hm solve input=MaintainedEquationChartMachine.append input.1 (cut w hm solve input).2 := by
  simp only [next,h,if_true]

end ImpDichotomy.Complexity.MaintainedMixedStepMachine

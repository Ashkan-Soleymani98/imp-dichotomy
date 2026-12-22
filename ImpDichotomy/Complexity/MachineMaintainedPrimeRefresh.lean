import ImpDichotomy.Complexity.MaintainedPrimeLearningCorrectness
import ImpDichotomy.Complexity.CurrentPrimeLearningStepCorrectness

/-!
# Actual refresh from the current prime matrix before learning

Only the selected prime chart is regenerated from its current matrix. All
other supplied prime anchors and directions remain unchanged. Prepending the
fresh keyed entry makes lookup exact even on duplicate raw prime tags. The
semantic current-chart/matrix coherence is derived from this actual program.
-/

namespace ImpDichotomy.Complexity.MaintainedPrimeRefreshMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev State := MaintainedPrimeLearningMachine.State p
abbrev Context := MaintainedPrimeLearningMachine.Context (D := D)
abbrev inputEncoding := MaintainedPrimeLearningMachine.inputEncoding (D := D) p

def encodeWord (word : List (ZMod p)) : List ℕ := word.map ZMod.val

noncomputable def encodeWordComputableInPolyTime :
    TM2ComputableInPolyTime (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p))
      UnboundedParserMachine.natListEncoding (encodeWord p) :=
  encodedListMapComputableInPolyTime (singletonEncoding (ZMod p)) finEncodingNatBool ZMod.val
    (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : ZMod p=>a.val))

def encodeDirection (row : ℕ×List (ZMod p)) : List ℕ := encodeWord p row.2

noncomputable def encodeDirectionComputableInPolyTime :
    TM2ComputableInPolyTime (FiniteFieldBasisMachine.directionEncoding (F := ZMod p))
      UnboundedParserMachine.natListEncoding (encodeDirection p) :=
  MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingNatBool
    (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p))) (encodeWordComputableInPolyTime p)

def encodeAffine (data : FiniteFieldAffineMapMachine.AffineData (F := ZMod p)) : MaintainedLinearChartMachine.Chart :=
  (encodeWord p data.1,data.2.map (encodeDirection p))

noncomputable def encodeAffineComputableInPolyTime :
    TM2ComputableInPolyTime (FiniteFieldAffineMapMachine.affineEncoding (F := ZMod p))
      MaintainedLinearChartMachine.chartEncoding (encodeAffine p) := by
  have hp := MachineComposition.comp (productFirstTotalComputableInPolyTime
    (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)) (FiniteFieldBasisMachine.basisEncoding (F := ZMod p)))
    (encodeWordComputableInPolyTime p)
  have hb := MachineComposition.comp (productSecondTotalComputableInPolyTime
    (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)) (FiniteFieldBasisMachine.basisEncoding (F := ZMod p)))
    (encodedListMapComputableInPolyTime (FiniteFieldBasisMachine.directionEncoding (F := ZMod p))
      UnboundedParserMachine.natListEncoding (encodeDirection p) (encodeDirectionComputableInPolyTime p))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hb

noncomputable def currentChart (state : State p) : MaintainedLinearChartMachine.Chart :=
  encodeAffine p (CurrentPrimeLearningStepMachine.current p state)

noncomputable def currentChartComputableInPolyTime :
    TM2ComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
      MaintainedLinearChartMachine.chartEncoding (currentChart p) :=
  MachineComposition.comp (CurrentPrimeLearningStepMachine.currentComputableInPolyTime p) (encodeAffineComputableInPolyTime p)

noncomputable def refresh (input : State p×Context (D := D)) : Context (D := D) :=
  ((((p,currentChart p input.1)::input.2.1.1),input.2.1.2),input.2.2)

noncomputable def refreshComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (MaintainedPrimeLearningMachine.contextEncoding (D := D)) (refresh p) := by
  let es := AffineEquationStepMachine.stateEncoding (F := ZMod p)
  let er := MaintainedLinearChartMachine.referenceEncoding (D := D)
  let eq := ScopedInstanceMachine.encoding (D := D)
  have hs := productFirstTotalComputableInPolyTime es (MaintainedPrimeLearningMachine.contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime es (MaintainedPrimeLearningMachine.contextEncoding (D := D))
  have href := MachineComposition.comp hc (productFirstTotalComputableInPolyTime er eq)
  have hquery := MachineComposition.comp hc (productSecondTotalComputableInPolyTime er eq)
  have hcharts := MachineComposition.comp href (productFirstTotalComputableInPolyTime MaintainedLinearChartMachine.encoding eq)
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime MaintainedLinearChartMachine.encoding eq)
  have hchart := MachineComposition.comp hs (currentChartComputableInPolyTime p)
  have hentry := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime (inputEncoding (D := D) p) finEncodingNatBool p) hchart
  have hone := MachineComposition.comp hentry (FoldMachine.singletonComputableInPolyTime MaintainedLinearChartMachine.entryEncoding)
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone hcharts)
    (FoldMachine.appendComputableInPolyTime MaintainedLinearChartMachine.entryEncoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hraw) hquery

theorem selected_refresh (input : State p×Context (D := D)) :
    MaintainedPrimeLearningMachine.selectedChart p (refresh p input)=currentChart p input.1 := by
  simp [MaintainedPrimeLearningMachine.selectedChart,refresh,MaintainedLinearChartMachine.lookup_cons]

theorem other_refresh (input : State p×Context (D := D)) (q : ℕ) (hqp : q≠p) :
    MaintainedLinearChartMachine.lookup ((refresh p input).1.1,q)=
      MaintainedLinearChartMachine.lookup (input.2.1.1,q) := by
  simp only [refresh,MaintainedLinearChartMachine.lookup_cons,Ne.symm hqp,if_false]

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : State p×Context (D := D)) :=
  MaintainedPrimeLearningMachine.run p w hm alphabet solve (input.1,refresh p input)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (MaintainedPrimeLearningMachine.resultEncoding p) (run p w hm alphabet solve) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
      (MaintainedPrimeLearningMachine.contextEncoding (D := D))) (refreshComputableInPolyTime p))
    (MaintainedPrimeLearningMachine.computableInPolyTime p w hm alphabet solve hsolve)

end ImpDichotomy.Complexity.MaintainedPrimeRefreshMachine

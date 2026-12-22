import ImpDichotomy.Complexity.MaintainedPrimeParameterCorrectness
import ImpDichotomy.Complexity.MachineAffineLearning
import ImpDichotomy.Complexity.MachineAffineEquationStep
import ImpDichotomy.Complexity.MachineFiniteFieldAffineMap

/-!
# Actual learning, dual transport, equation append and Gaussian regeneration

The queried tuple is evaluated through supplied maintained directions and
all maintained prime anchors. The learning and transported-row flags remain
separate. On arbitrary raw inputs the current chart need not agree with the
matrix; mathematical step correctness states that coherence guard explicitly.
-/

namespace ImpDichotomy.Complexity.MaintainedPrimeLearningMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev Context := MaintainedPrimeParameterMachine.Context (D := D)
abbrev contextEncoding := MaintainedPrimeParameterMachine.contextEncoding (D := D)
abbrev State := AffineEquationStepMachine.State (F := ZMod p)
abbrev AffineData := FiniteFieldAffineMapMachine.AffineData (F := ZMod p)
def inputEncoding := ProductMachine.encoding (AffineEquationStepMachine.stateEncoding (F := ZMod p)) (contextEncoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (AffineEquationStepMachine.resultEncoding (F := ZMod p))

def decodeWord (word : List ℕ) : List (ZMod p) := word.map Nat.cast

noncomputable def decodeWordComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.natListEncoding (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)) (decodeWord p) :=
  encodedListMapComputableInPolyTime finEncodingNatBool (singletonEncoding (ZMod p)) Nat.cast
    (NatPrimeResidueMachine.computableInPolyTime p)

def decodeDirection (word : List ℕ) : ℕ×List (ZMod p) := (0,decodeWord p word)

noncomputable def decodeDirectionComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.natListEncoding (FiniteFieldBasisMachine.directionEncoding (F := ZMod p)) (decodeDirection p) :=
  fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (constantEncodedComputableInPolyTime UnboundedParserMachine.natListEncoding finEncodingNatBool 0) (decodeWordComputableInPolyTime p)

noncomputable def selectedChart (context : Context (D := D)) : MaintainedLinearChartMachine.Chart :=
  MaintainedLinearChartMachine.lookup (context.1.1,p)

noncomputable def selectedChartComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D)) MaintainedLinearChartMachine.chartEncoding (selectedChart p) := by
  have href := productFirstTotalComputableInPolyTime (MaintainedLinearChartMachine.referenceEncoding (D := D))
    (ScopedInstanceMachine.encoding (D := D))
  have hcharts := MachineComposition.comp href (productFirstTotalComputableInPolyTime MaintainedLinearChartMachine.encoding
    (ScopedInstanceMachine.encoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcharts
    (constantEncodedComputableInPolyTime (contextEncoding (D := D)) finEncodingNatBool p)) MaintainedLinearChartMachine.lookupComputableInPolyTime

noncomputable def affine (context : Context (D := D)) : AffineData p :=
  (decodeWord p (selectedChart p context).1,(selectedChart p context).2.map (decodeDirection p))

noncomputable def affineComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (FiniteFieldAffineMapMachine.affineEncoding (F := ZMod p)) (affine p) := by
  have hs := selectedChartComputableInPolyTime (D := D) p
  have hp := MachineComposition.comp hs (productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    MaintainedLinearChartMachine.directionWordsEncoding)
  have hpoint := MachineComposition.comp hp (decodeWordComputableInPolyTime p)
  have hd := MachineComposition.comp hs (productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    MaintainedLinearChartMachine.directionWordsEncoding)
  have hb := MachineComposition.comp hd (encodedListMapComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FiniteFieldBasisMachine.directionEncoding (F := ZMod p)) (decodeDirection p) (decodeDirectionComputableInPolyTime p))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hpoint hb

noncomputable def declarations (context : Context (D := D)) : List Unit := (selectedChart p context).2.map (fun _=>())

noncomputable def declarationsComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D)) UnitVectorMachine.columnsEncoding (declarations p) := by
  have hd := MachineComposition.comp (selectedChartComputableInPolyTime (D := D) p)
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding MaintainedLinearChartMachine.directionWordsEncoding)
  exact MachineComposition.comp hd (encodedListMapComputableInPolyTime UnboundedParserMachine.natListEncoding (singletonEncoding Unit)
    (fun _=>()) (constantEncodedComputableInPolyTime UnboundedParserMachine.natListEncoding (singletonEncoding Unit) ()))

noncomputable def learned (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) :
    List (ZMod p)×(List (ZMod p)×ZMod p) :=
  AffineLearningMachine.fullEquation alphabet (MaintainedPrimeParameterMachine.test p w hm solve) (declarations p context,context)

noncomputable def learnedComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (AnchoredAffineLearningMachine.equationEncoding (F := ZMod p)) (learned p w hm alphabet solve) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (declarationsComputableInPolyTime p)
    (idComputableInPolyTime (contextEncoding (D := D))))
    (AffineLearningMachine.computableInPolyTime (contextEncoding (D := D)) alphabet _
      (MaintainedPrimeParameterMachine.testComputableInPolyTime p w hm solve hsolve))

noncomputable def needsCut (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : Bool :=
  (AffineLearningMachine.outside (MaintainedPrimeParameterMachine.test p w hm solve) (declarations p context,context)).1

noncomputable def needsCutComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool (needsCut p w hm solve) := by
  have ho := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (declarationsComputableInPolyTime p)
    (idComputableInPolyTime (contextEncoding (D := D))))
    (AffineLearningMachine.outsideComputableInPolyTime (contextEncoding (D := D)) _
      (MaintainedPrimeParameterMachine.testComputableInPolyTime p w hm solve hsolve))
  exact MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)))

noncomputable def transportInput (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : AffineEquationTransportMachine.Input (F := ZMod p) :=
  ((affine p context).1,((affine p context).2,learned p w hm alphabet solve context))

noncomputable def transportInputComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (AffineEquationTransportMachine.inputEncoding (F := ZMod p))
      (transportInput p w hm alphabet solve) := by
  have ha := affineComputableInPolyTime (D := D) p
  have hp := MachineComposition.comp ha (productFirstTotalComputableInPolyTime (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p))
    (FiniteFieldBasisMachine.basisEncoding (F := ZMod p)))
  have hb := MachineComposition.comp ha (productSecondTotalComputableInPolyTime (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p))
    (FiniteFieldBasisMachine.basisEncoding (F := ZMod p)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb (learnedComputableInPolyTime p w hm alphabet solve hsolve))

noncomputable def advance (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : State p×Context (D := D)) :=
  AffineEquationStepMachine.run (input.1,transportInput p w hm alphabet solve input.2)

noncomputable def advanceComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (AffineEquationStepMachine.resultEncoding (F := ZMod p))
      (advance p w hm alphabet solve) := by
  have hs := productFirstTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p)) (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p)) (contextEncoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
    (MachineComposition.comp hc (transportInputComputableInPolyTime p w hm alphabet solve hsolve)))
    (AffineEquationStepMachine.computableInPolyTime (F := ZMod p))

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : State p×Context (D := D)) :=
  (needsCut p w hm solve input.2,advance p w hm alphabet solve input)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (resultEncoding p) (run p w hm alphabet solve) := by
  have hc := productSecondTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p)) (contextEncoding (D := D))
  have hcut := MachineComposition.comp hc (needsCutComputableInPolyTime p w hm solve hsolve)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hcut
    (advanceComputableInPolyTime p w hm alphabet solve hsolve)

end ImpDichotomy.Complexity.MaintainedPrimeLearningMachine

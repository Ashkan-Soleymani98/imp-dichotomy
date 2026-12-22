import ImpDichotomy.Complexity.MaintainedLinearFibreCorrectness

/-!
# Actual prime-parameter evaluation through supplied maintained directions

The current direction words are read from the supplied keyed chart. Their
linear combination is inserted only in the selected prime block; all prime
anchors come from that same maintained chart data. The reference supplies
column names and kernel inverse dictionaries, not a new Gaussian point.
-/

namespace ImpDichotomy.Complexity.MaintainedPrimeParameterMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev Reference := MaintainedLinearChartMachine.Reference (D := D)
abbrev parameterEncoding := LinearParameterFibreMachine.vectorEncoding p
def wordInputEncoding := ProductMachine.encoding (parameterEncoding p) (MaintainedLinearChartMachine.referenceEncoding (D := D))
abbrev Context := Reference (D := D)×ScopedInstanceMachine.Data (D := D)
def contextEncoding := ProductMachine.encoding (MaintainedLinearChartMachine.referenceEncoding (D := D))
  (ScopedInstanceMachine.encoding (D := D))
def inputEncoding := ProductMachine.encoding (parameterEncoding p) (contextEncoding (D := D))

noncomputable def directions (reference : Reference (D := D)) : List LinearParameterFibreMachine.Row :=
  (MaintainedLinearChartMachine.lookup (reference.1,p)).2.map (fun word=>(0,word))

noncomputable def directionsComputableInPolyTime :
    TM2ComputableInPolyTime (MaintainedLinearChartMachine.referenceEncoding (D := D)) LinearParameterFibreMachine.rowsEncoding (directions p) := by
  have hcharts := productFirstTotalComputableInPolyTime MaintainedLinearChartMachine.encoding (ScopedInstanceMachine.encoding (D := D))
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcharts
    (constantEncodedComputableInPolyTime (MaintainedLinearChartMachine.referenceEncoding (D := D)) finEncodingNatBool p))
    MaintainedLinearChartMachine.lookupComputableInPolyTime
  have hwords := MachineComposition.comp hlookup (productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    MaintainedLinearChartMachine.directionWordsEncoding)
  have htag := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (constantEncodedComputableInPolyTime UnboundedParserMachine.natListEncoding finEncodingNatBool 0)
    (idComputableInPolyTime UnboundedParserMachine.natListEncoding)
  exact MachineComposition.comp hwords (encodedListMapComputableInPolyTime UnboundedParserMachine.natListEncoding
    LinearParameterFibreMachine.rowEncoding (fun word=>(0,word)) htag)

noncomputable def word (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Reference (D := D)) : List ℕ :=
  IndexedContextMapMachine.mapFrom (LinearParameterFibreMachine.wordEntry p)
    (directions p input.2,input.1) 0 (ActiveLinearCoordinateMachine.columns w hm p input.2.2)

noncomputable def wordComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (wordInputEncoding (D := D) p) UnboundedParserMachine.natListEncoding (word p w hm) := by
  have hz := productFirstTotalComputableInPolyTime (parameterEncoding p) (MaintainedLinearChartMachine.referenceEncoding (D := D))
  have href := productSecondTotalComputableInPolyTime (parameterEncoding p) (MaintainedLinearChartMachine.referenceEncoding (D := D))
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime MaintainedLinearChartMachine.encoding
    (ScopedInstanceMachine.encoding (D := D)))
  have hcols := MachineComposition.comp hraw (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  have hrows := MachineComposition.comp href (directionsComputableInPolyTime p)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hz))
    (IndexedContextMapMachine.computableInPolyTime finEncodingNatBool finEncodingNatBool
      (LinearParameterFibreMachine.wordContextEncoding p) (LinearParameterFibreMachine.wordEntry p)
      (LinearParameterFibreMachine.wordEntryComputableInPolyTime p))

noncomputable def probe (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Reference (D := D)) : LinearAffineProbeMachine.Probe :=
  MaintainedLinearChartMachine.direction p (word p w hm input)

noncomputable def probeComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (wordInputEncoding (D := D) p) LinearAffineProbeMachine.probeEncoding (probe p w hm) :=
  MachineComposition.comp (wordComputableInPolyTime p w hm) (MaintainedLinearChartMachine.directionComputableInPolyTime p)

noncomputable def classes (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Context (D := D)) : LinearFibreMachine.Named (D := D) :=
  MaintainedLinearChartMachine.assignment w hm (probe p w hm (input.1,input.2.1),input.2.1)

noncomputable def classesComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (LinearFibreMachine.namedEncoding (D := D)) (classes p w hm) := by
  have hz := productFirstTotalComputableInPolyTime (parameterEncoding p) (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (parameterEncoding p) (contextEncoding (D := D))
  have href := MachineComposition.comp hc (productFirstTotalComputableInPolyTime
    (MaintainedLinearChartMachine.referenceEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz href)
    (probeComputableInPolyTime p w hm)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp href)
    (MaintainedLinearChartMachine.assignmentComputableInPolyTime w hm)

noncomputable def fibre (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Context (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  LinearFibreMachine.fibre (input.2.2,classes p w hm input)

noncomputable def fibreComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (ScopedInstanceMachine.encoding (D := D)) (fibre p w hm) := by
  have hc := productSecondTotalComputableInPolyTime (parameterEncoding p) (contextEncoding (D := D))
  have hquery := MachineComposition.comp hc (productSecondTotalComputableInPolyTime
    (MaintainedLinearChartMachine.referenceEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hquery (classesComputableInPolyTime p w hm))
    LinearFibreMachine.computableInPolyTime

noncomputable def test (w : (Fin m→D)→D) (hm : 2 ≤ m) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : List (ZMod p)×Context (D := D)) : Bool := solve (fibre p w hm input)

noncomputable def testComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) finEncodingBoolBool (test p w hm solve) :=
  MachineComposition.comp (fibreComputableInPolyTime p w hm) hsolve

end ImpDichotomy.Complexity.MaintainedPrimeParameterMachine

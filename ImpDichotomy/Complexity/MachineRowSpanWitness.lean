import ImpDichotomy.Complexity.MachineKernelBasis
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.Complexity.MachineListTake
import ImpDichotomy.LinearAlgebra.SpanWitness

/-! # Actual binary row-span coefficient output

The augmented transposed system has one explicit variable per supplied row,
plus a final homogenizing variable. A checked kernel spanning list is scanned
for a vector with nonzero final coordinate. Normalized division makes that
coordinate one; prefix selection returns the actual source-row coefficients.
-/

namespace ImpDichotomy.Complexity.RowSpanWitnessMachine

open Turing Computability MachineComposition LinearAlgebra

abbrev RowData := List RationalCoefficient
abbrev MatrixData := List RowData
def matrixQueryEncoding : FinEncoding (MatrixData × RowData) :=
  ProductMachine.encoding RowReductionMachine.encoding RationalRowMachine.encoding
def encoding : FinEncoding (List Unit × (MatrixData × RowData)) :=
  ProductMachine.encoding UnitVectorMachine.columnsEncoding matrixQueryEncoding
def resultEncoding : FinEncoding (Bool × RowData) := ProductMachine.encoding finEncodingBoolBool RationalRowMachine.encoding

def columnValue (pair : RowData × ℕ) : RationalCoefficient := IndexedPolynomialMachine.lookupValue (pair.2,pair.1)

noncomputable def columnValueComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RationalRowMachine.encoding finEncodingNatBool)
      RawFractionMachine.encoding columnValue :=
  MachineComposition.comp (productSwapComputableInPolyTime RationalRowMachine.encoding finEncodingNatBool)
    IndexedPolynomialMachine.lookupComputableInPolyTime

def equation (pair : Unit × (ℕ × (MatrixData × RowData))) : RowData :=
  pair.2.2.1.map (fun r => columnValue (r,pair.2.1)) ++
    [NormalizedFractionMachine.neg (IndexedPolynomialMachine.lookupValue (pair.2.1,pair.2.2.2))]

noncomputable def equationComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit)
      (ProductMachine.encoding finEncodingNatBool matrixQueryEncoding)) RationalRowMachine.encoding equation := by
  let ec := ProductMachine.encoding finEncodingNatBool matrixQueryEncoding
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding Unit) ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool matrixQueryEncoding)
  have hp := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool matrixQueryEncoding)
  have hm := MachineComposition.comp hp (productFirstTotalComputableInPolyTime RowReductionMachine.encoding RationalRowMachine.encoding)
  have hq := MachineComposition.comp hp (productSecondTotalComputableInPolyTime RowReductionMachine.encoding RationalRowMachine.encoding)
  have hv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hi)
    (encodedListMapWithContextComputableInPolyTime RationalRowMachine.encoding RawFractionMachine.encoding finEncodingNatBool
      columnValue columnValueComputableInPolyTime)
  have hneg := MachineComposition.comp (MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hq) IndexedPolynomialMachine.lookupComputableInPolyTime)
    NormalizedFractionMachine.negComputableInPolyTime
  have hlast := MachineComposition.comp hneg (FoldMachine.singletonComputableInPolyTime RawFractionMachine.encoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hlast)
    (FoldMachine.appendComputableInPolyTime RawFractionMachine.encoding)

def equations (pair : List Unit × (MatrixData × RowData)) : MatrixData :=
  IndexedContextMapMachine.mapFrom equation pair.2 0 pair.1

noncomputable def equationsComputableInPolyTime : TM2ComputableInPolyTime encoding RowReductionMachine.encoding equations :=
  IndexedContextMapMachine.computableInPolyTime (singletonEncoding Unit) RationalRowMachine.encoding matrixQueryEncoding
    equation equationComputableInPolyTime

def coefficientSlots (pair : List Unit × (MatrixData × RowData)) : List Unit := pair.2.1.map (fun _ => ())++[()]
def lastIndex (pair : List Unit × (MatrixData × RowData)) : ℕ := pair.2.1.length

noncomputable def rowsComputableInPolyTime : TM2ComputableInPolyTime encoding RowReductionMachine.encoding (fun pair => pair.2.1) :=
  MachineComposition.comp (productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding matrixQueryEncoding)
    (productFirstTotalComputableInPolyTime RowReductionMachine.encoding RationalRowMachine.encoding)

noncomputable def coefficientSlotsComputableInPolyTime : TM2ComputableInPolyTime encoding UnitVectorMachine.columnsEncoding coefficientSlots := by
  have hu := encodedListMapComputableInPolyTime RationalRowMachine.encoding (singletonEncoding Unit) (fun _ : RowData => ())
    (constantEncodedComputableInPolyTime RationalRowMachine.encoding (singletonEncoding Unit) ())
  have hi := MachineComposition.comp rowsComputableInPolyTime hu
  have hlast := constantEncodedComputableInPolyTime encoding UnitVectorMachine.columnsEncoding [()]
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hlast)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))

noncomputable def lastIndexComputableInPolyTime : TM2ComputableInPolyTime encoding finEncodingNatBool lastIndex :=
  MachineComposition.comp rowsComputableInPolyTime (ListLengthMachine.computableInPolyTime RationalRowMachine.encoding)

def kernelRowsData (pair : List Unit × (MatrixData × RowData)) : MatrixData :=
  KernelBasisMachine.spanning (coefficientSlots pair,equations pair)

noncomputable def kernelRowsComputableInPolyTime : TM2ComputableInPolyTime encoding RowReductionMachine.encoding kernelRowsData :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator coefficientSlotsComputableInPolyTime equationsComputableInPolyTime)
    KernelBasisMachine.spanningComputableInPolyTime

def tagged (pair : RowData × ℕ) : Bool × RowData :=
  (decide ((IndexedPolynomialMachine.lookupValue (pair.2,pair.1)).numerator≠0),pair.1)

noncomputable def taggedComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RationalRowMachine.encoding finEncodingNatBool) resultEncoding tagged := by
  have ht := MachineComposition.comp columnValueComputableInPolyTime RawFractionZeroMachine.computableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator ht
    (productFirstTotalComputableInPolyTime RationalRowMachine.encoding finEncodingNatBool)

def chosen (pair : MatrixData × ℕ) : Bool × RowData :=
  let found := FindFirstMachine.select Prod.fst (false,[]) (pair.1.map (fun r => tagged (r,pair.2)))
  (found.1,found.2.2)

noncomputable def chosenComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowReductionMachine.encoding finEncodingNatBool) resultEncoding chosen := by
  have hm := encodedListMapWithContextComputableInPolyTime RationalRowMachine.encoding resultEncoding finEncodingNatBool
    tagged taggedComputableInPolyTime
  have ht := productFirstTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding
  have hs := MachineComposition.comp hm (FindFirstMachine.computableInPolyTime resultEncoding (false,[]) Prod.fst ht)
  have hb := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool resultEncoding)
  have hp := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool resultEncoding)
  have hr := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hr

def finish (pair : (Bool × RowData) × ℕ) : Bool × RowData :=
  (pair.1.1,(RationalRowMachine.divide (pair.1.2,IndexedPolynomialMachine.lookupValue (pair.2,pair.1.2))).take pair.2)

noncomputable def finishComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding resultEncoding finEncodingNatBool) resultEncoding finish := by
  have hp := productFirstTotalComputableInPolyTime resultEncoding finEncodingNatBool
  have hn := productSecondTotalComputableInPolyTime resultEncoding finEncodingNatBool
  have hb := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  have hr := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hr) IndexedPolynomialMachine.lookupComputableInPolyTime
  have hv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr ht) RationalRowMachine.divideComputableInPolyTime
  have hc := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hn)
    (ListTakeMachine.computableInPolyTime RawFractionMachine.encoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hc

def solve (pair : List Unit × (MatrixData × RowData)) : Bool × RowData :=
  finish (chosen (kernelRowsData pair,lastIndex pair),lastIndex pair)

noncomputable def computableInPolyTime : TM2ComputableInPolyTime encoding resultEncoding solve := by
  have hc := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator kernelRowsComputableInPolyTime lastIndexComputableInPolyTime)
    chosenComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc lastIndexComputableInPolyTime)
    finishComputableInPolyTime

end ImpDichotomy.Complexity.RowSpanWitnessMachine

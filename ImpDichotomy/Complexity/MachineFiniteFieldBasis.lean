import ImpDichotomy.Complexity.FiniteFieldWitnessCorrectness
import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineListFlatten

/-!
# Actual affine particular solution and homogeneous leading-witness output

There is one candidate query per explicit declared coordinate. Its pins set
all earlier coordinates to zero and the selected coordinate to one. Each
query calls the actual finite-field witness program. Successful results
retain their pivot index; all arrays remain stack data.
-/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open Turing Computability MachineComposition FiniteFieldRowMachine FiniteFieldPinMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def beforeOrAt (arg : ℕ × ℕ) : Bool := decide (arg.1≤arg.2)

noncomputable def beforeOrAtComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingBoolBool beforeOrAt := by
  have hlt:=MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool finEncodingNatBool)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime)
  have heq : (fun arg : ℕ × ℕ => !decide (arg.2<arg.1))=beforeOrAt := by
    funext arg
    apply Bool.eq_iff_iff.mpr
    simp [beforeOrAt]
  simpa only [Function.comp_def,id_eq,Prod.swap,heq] using MachineComposition.comp hlt booleanNotComputableInPolyTime

def prefixPin (arg : ℕ × ℕ) : ℕ × F := (arg.1,if arg.1=arg.2 then 1 else 0)

noncomputable def prefixPinComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
      (NumberedPinMachine.pinEncoding (D := F)) prefixPin := by
  let ein:=ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have hi:=productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have ht:=natEqualityComputableInPolyTime
  have hone:=constantEncodedComputableInPolyTime ein (scalarEncoding (F := F)) 1
  have hz:=constantEncodedComputableInPolyTime ein (scalarEncoding (F := F)) 0
  have hv:=ConditionalMachine.branchComputableInPolyTime ein scalarEncoding ProductMachine.Symbol.separator ht hone hz
  simpa only [Function.comp_def,prefixPin,decide_eq_true_eq] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hv

def prefixPins (data : List Unit × ℕ) : List (ℕ × F) :=
  ((UnitVectorMachine.indices data.1).filter (fun i => beforeOrAt (i,data.2))).map (fun i => prefixPin (i,data.2))

noncomputable def prefixPinsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding finEncodingNatBool)
      (FiniteFieldPinMachine.pinsEncoding (F := F)) prefixPins := by
  have hc:=productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding finEncodingNatBool
  have hj:=productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding finEncodingNatBool
  have hi:=MachineComposition.comp hc UnitVectorMachine.indicesComputableInPolyTime
  have hf:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hj)
    (ContextFilterMachine.computableInPolyTime finEncodingNatBool finEncodingNatBool beforeOrAt beforeOrAtComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hj)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool NumberedPinMachine.pinEncoding finEncodingNatBool
      prefixPin prefixPinComputableInPolyTime)

def homogeneousRow (r : RowData F) : RowData F := (0,r.2)
def homogeneous (data : List Unit × List (RowData F)) : List Unit × List (RowData F) :=
  (data.1,data.2.map homogeneousRow)

noncomputable def homogeneousComputableInPolyTime :
    TM2ComputableInPolyTime (systemEncoding (F := F)) systemEncoding homogeneous := by
  have hd:=productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (rowsEncoding (F := F))
  have hr:=productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (rowsEncoding (F := F))
  have hrow:=fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime (rowEncoding (F := F)) (scalarEncoding (F := F)) (0 : F))
    (productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) coefficientsEncoding)
  have hrows:=MachineComposition.comp hr (encodedListMapComputableInPolyTime rowEncoding rowEncoding homogeneousRow hrow)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hrows

def query (data : ℕ × (List Unit × List (RowData F))) : List Unit × List (RowData F) :=
  pinnedSystem (prefixPins (data.2.1,data.1),homogeneous data.2)

noncomputable def queryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (systemEncoding (F := F))) systemEncoding query := by
  have hj:=productFirstTotalComputableInPolyTime finEncodingNatBool (systemEncoding (F := F))
  have hs:=productSecondTotalComputableInPolyTime finEncodingNatBool (systemEncoding (F := F))
  have hd:=MachineComposition.comp hs (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding rowsEncoding)
  have hp:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hj) (prefixPinsComputableInPolyTime (F := F))
  have hh:=MachineComposition.comp hs (homogeneousComputableInPolyTime (F := F))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hh) pinnedSystemComputableInPolyTime

def candidateEncoding := ProductMachine.encoding finEncodingNatBool (WitnessSearchMachine.outputEncoding (D := F))
def directionEncoding := ProductMachine.encoding finEncodingNatBool (coefficientsEncoding (F := F))
def basisEncoding := FoldMachine.listEncoding (directionEncoding (F := F))

noncomputable def candidate (data : ℕ × (List Unit × List (RowData F))) : ℕ × (Bool × List F) :=
  (data.1,findSolution (query data))

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (systemEncoding (F := F))) candidateEncoding candidate := by
  have hw:=MachineComposition.comp (queryComputableInPolyTime (F := F)) (findSolutionComputableInPolyTime (F := F))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime finEncodingNatBool (systemEncoding (F := F))) hw

def select (answer : ℕ × (Bool × List F)) : List (ℕ × List F) :=
  if answer.2.1 then [(answer.1,answer.2.2)] else []

noncomputable def selectComputableInPolyTime :
    TM2ComputableInPolyTime (candidateEncoding (F := F)) basisEncoding select := by
  have hj:=productFirstTotalComputableInPolyTime finEncodingNatBool (WitnessSearchMachine.outputEncoding (D := F))
  have hv:=productSecondTotalComputableInPolyTime finEncodingNatBool (WitnessSearchMachine.outputEncoding (D := F))
  have hf:=MachineComposition.comp hv (productFirstTotalComputableInPolyTime finEncodingBoolBool coefficientsEncoding)
  have hx:=MachineComposition.comp hv (productSecondTotalComputableInPolyTime finEncodingBoolBool coefficientsEncoding)
  have hpair:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hx
  have hone:=MachineComposition.comp hpair (FoldMachine.singletonComputableInPolyTime directionEncoding)
  have hz:=constantEncodedComputableInPolyTime (candidateEncoding (F := F)) (basisEncoding (F := F)) []
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hf hone hz

noncomputable def basis (data : List Unit × List (RowData F)) : List (ℕ × List F) :=
  ((UnitVectorMachine.indices data.1).map (fun j => candidate (j,data))).flatMap select

noncomputable def basisComputableInPolyTime :
    TM2ComputableInPolyTime (systemEncoding (F := F)) basisEncoding basis := by
  have hi:=MachineComposition.comp (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (rowsEncoding (F := F)))
    UnitVectorMachine.indicesComputableInPolyTime
  have hcs:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi (idComputableInPolyTime systemEncoding))
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool candidateEncoding systemEncoding candidate candidateComputableInPolyTime)
  exact MachineComposition.comp hcs (ListFlattenMachine.flatMapComputableInPolyTime candidateEncoding directionEncoding select selectComputableInPolyTime)

noncomputable def output (data : List Unit × List (RowData F)) : (Bool × List F) × List (ℕ × List F) :=
  (findSolution data,basis data)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (systemEncoding (F := F))
      (ProductMachine.encoding (WitnessSearchMachine.outputEncoding (D := F)) basisEncoding) output :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator findSolutionComputableInPolyTime basisComputableInPolyTime

end ImpDichotomy.Complexity.FiniteFieldBasisMachine

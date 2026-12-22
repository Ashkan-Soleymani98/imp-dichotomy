import ImpDichotomy.Complexity.MachineFiniteFieldDot

/-! # Actual dual-system conversion of a learned parameter equation

The input holds a current point, labelled direction words and the learned
anchor/coefficient/target words. The real finite-field Gaussian witness
program solves for ambient coefficients. Its flag is retained on all raw
inputs. No inverse matrix or linear-functional oracle is used at runtime.
-/

namespace ImpDichotomy.Complexity.AffineEquationTransportMachine

open Turing Computability MachineComposition FiniteFieldRowMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Vector := List F
abbrev Direction := ℕ × Vector (F := F)
abbrev Input := Vector (F := F) × (List (Direction (F := F)) × (Vector (F := F) × (Vector (F := F) × F)))

abbrev vectorEncoding := coefficientsEncoding (F := F)
def directionEncoding := ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F))
def basisEncoding := FoldMachine.listEncoding (directionEncoding (F := F))
def learnedEncoding := ProductMachine.encoding (vectorEncoding (F := F))
  (ProductMachine.encoding (vectorEncoding (F := F)) (scalarEncoding (F := F)))
def restEncoding := ProductMachine.encoding (basisEncoding (F := F)) (learnedEncoding (F := F))
def inputEncoding := ProductMachine.encoding (vectorEncoding (F := F)) (restEncoding (F := F))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (rowEncoding (F := F))

def point (input : Input (F := F)) := input.1
def basis (input : Input (F := F)) := input.2.1
def anchor (input : Input (F := F)) := input.2.2.1
def learnedCoefficients (input : Input (F := F)) := input.2.2.2.1
def target (input : Input (F := F)) := input.2.2.2.2

noncomputable def pointComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (vectorEncoding (F := F)) point :=
  productFirstTotalComputableInPolyTime _ _
noncomputable def basisComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (basisEncoding (F := F)) basis :=
  MachineComposition.comp (productSecondTotalComputableInPolyTime _ _) (productFirstTotalComputableInPolyTime _ _)
noncomputable def anchorComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (vectorEncoding (F := F)) anchor :=
  MachineComposition.comp (MachineComposition.comp (productSecondTotalComputableInPolyTime _ _)
    (productSecondTotalComputableInPolyTime _ _)) (productFirstTotalComputableInPolyTime _ _)
noncomputable def learnedCoefficientsComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (vectorEncoding (F := F)) learnedCoefficients :=
  MachineComposition.comp (MachineComposition.comp (MachineComposition.comp (productSecondTotalComputableInPolyTime _ _)
    (productSecondTotalComputableInPolyTime _ _)) (productSecondTotalComputableInPolyTime _ _)) (productFirstTotalComputableInPolyTime _ _)
noncomputable def targetComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (scalarEncoding (F := F)) target :=
  MachineComposition.comp (MachineComposition.comp (MachineComposition.comp (productSecondTotalComputableInPolyTime _ _)
    (productSecondTotalComputableInPolyTime _ _)) (productSecondTotalComputableInPolyTime _ _)) (productSecondTotalComputableInPolyTime _ _)

def dualEntry (input : Direction (F := F) × (ℕ × Vector (F := F))) : RowData F :=
  (input.2.2[input.2.1]?.getD 0,input.1.2)

noncomputable def dualEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (directionEncoding (F := F))
      (ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F)))) (rowEncoding (F := F)) dualEntry := by
  have hd:=productFirstTotalComputableInPolyTime (directionEncoding (F := F)) (ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F)))
  have hc:=productSecondTotalComputableInPolyTime (directionEncoding (F := F)) (ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F)))
  have hi:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (vectorEncoding (F := F)))
  have hv:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (vectorEncoding (F := F)))
  have hvalue:=MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListIndexMachine.computableInPolyTime (scalarEncoding (F := F))))
    (optionGetDComputableInPolyTime (scalarEncoding (F := F)) (0 : F))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hvalue
    (MachineComposition.comp hd (productSecondTotalComputableInPolyTime finEncodingNatBool (vectorEncoding (F := F))))

def dualRows (input : List (Direction (F := F)) × Vector (F := F)) : List (RowData F) :=
  IndexedContextMapMachine.mapFrom dualEntry input.2 0 input.1

noncomputable def dualRowsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (basisEncoding (F := F)) (vectorEncoding (F := F)))
      (rowsEncoding (F := F)) dualRows :=
  IndexedContextMapMachine.computableInPolyTime (directionEncoding (F := F)) (rowEncoding (F := F))
    (vectorEncoding (F := F)) dualEntry dualEntryComputableInPolyTime

def dualSystem (input : Input (F := F)) : List Unit × List (RowData F) :=
  (input.1.map (fun _ => ()),dualRows (basis input,learnedCoefficients input))

noncomputable def dualSystemComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (FiniteFieldPinMachine.systemEncoding (F := F)) dualSystem := by
  have hcols:=MachineComposition.comp (pointComputableInPolyTime (F := F))
    (encodedListMapComputableInPolyTime (scalarEncoding (F := F)) (singletonEncoding Unit) (fun _ : F => ())
      (constantEncodedComputableInPolyTime (scalarEncoding (F := F)) (singletonEncoding Unit) ()))
  have hrows:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (basisComputableInPolyTime (F := F)) (learnedCoefficientsComputableInPolyTime (F := F))) dualRowsComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols hrows

noncomputable def dualSolution (input : Input (F := F)) : Bool × Vector (F := F) := FiniteFieldPinMachine.findSolution (dualSystem input)

noncomputable def dualSolutionComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (WitnessSearchMachine.outputEncoding (D := F)) dualSolution :=
  MachineComposition.comp dualSystemComputableInPolyTime FiniteFieldPinMachine.findSolutionComputableInPolyTime

noncomputable def globalTarget (input : Input (F := F)) : F :=
  target input+FiniteFieldDotMachine.dot (learnedCoefficients input,anchor input)+
    FiniteFieldDotMachine.dot ((dualSolution input).2,point input)

noncomputable def globalTargetComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (scalarEncoding (F := F)) globalTarget := by
  have hca:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (learnedCoefficientsComputableInPolyTime (F := F)) (anchorComputableInPolyTime (F := F))) FiniteFieldDotMachine.computableInPolyTime
  have ha:=MachineComposition.comp (dualSolutionComputableInPolyTime (F := F))
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F)))
  have hap:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (pointComputableInPolyTime (F := F))) FiniteFieldDotMachine.computableInPolyTime
  have hadd:=FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (scalarEncoding (F := F)) (scalarEncoding (F := F))) (scalarEncoding (F := F))
    (0 : F) 0 (fun pair : F × F => pair.1+pair.2)
  have hfirst:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (targetComputableInPolyTime (F := F)) hca) hadd
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfirst hap) hadd

noncomputable def transport (input : Input (F := F)) : Bool × RowData F :=
  ((dualSolution input).1,(globalTarget input,(dualSolution input).2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (resultEncoding (F := F)) transport := by
  have hs:=dualSolutionComputableInPolyTime (F := F)
  have hf:=MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F)))
  have ha:=MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator (globalTargetComputableInPolyTime (F := F)) ha)

end ImpDichotomy.Complexity.AffineEquationTransportMachine

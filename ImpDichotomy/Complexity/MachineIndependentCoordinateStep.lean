import ImpDichotomy.Complexity.MachineIndependentProjectionLearning

/-! # An actual independent-coordinate learning step

The current coordinate is either appended to the independent prefix or
contributes a full-projection equation. Rows retain the literal ordered
coordinate names used by their queries, including the target first.
-/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

open Turing Computability MachineComposition

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Equation := List F×(List F×F)
abbrev Row := List K×Equation (F := F)
abbrev State := List K×(List (Row (K := K) (F := F))×C)
def rowEncoding (ek : FinEncoding K) := ProductMachine.encoding (FoldMachine.listEncoding ek)
  (AnchoredAffineLearningMachine.equationEncoding (F := F))
def stateEncoding (ek : FinEncoding K) (ec : FinEncoding C) :=
  ProductMachine.encoding (FoldMachine.listEncoding ek)
    (ProductMachine.encoding (FoldMachine.listEncoding (rowEncoding (F := F) ek)) ec)
def stepEncoding (ek : FinEncoding K) (ec : FinEncoding C) :=
  ProductMachine.encoding ek (stateEncoding (F := F) ek ec)

def projectionContext (data : K×State (K := K) (F := F) (C := C)) : List K×C :=
  (data.1::data.2.1,data.2.2.2)

noncomputable def projectionContextComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C) :
    TM2ComputableInPolyTime (stepEncoding (F := F) ek ec)
      (IndependentProjectionLearningMachine.encoding ek ec) projectionContext := by
  let er := FoldMachine.listEncoding (rowEncoding (F := F) ek)
  let en := FoldMachine.listEncoding ek
  have hk := productFirstTotalComputableInPolyTime ek (stateEncoding (F := F) ek ec)
  have hs := productSecondTotalComputableInPolyTime ek (stateEncoding (F := F) ek ec)
  have hn := MachineComposition.comp hs (productFirstTotalComputableInPolyTime en (ProductMachine.encoding er ec))
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime en (ProductMachine.encoding er ec))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime er ec)
  have hsingle := MachineComposition.comp hk (FoldMachine.singletonComputableInPolyTime ek)
  have hnames := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsingle hn)
    (FoldMachine.appendComputableInPolyTime ek)
  simpa only [projectionContext,Function.comp_def,List.singleton_append] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hnames hc

def full (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) : Bool :=
  IndependentProjectionLearningMachine.zeroFiberFull alphabet solve (projectionContext data)

def row (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) : Row (K := K) (F := F) :=
  ((projectionContext data).1,IndependentProjectionLearningMachine.learned alphabet solve (projectionContext data))

def advance (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) : State (K := K) (F := F) (C := C) :=
  if full alphabet solve data then (data.2.1++[data.1],data.2.2)
  else (data.2.1,(row alphabet solve data::data.2.2.1,data.2.2.2))

noncomputable def fullComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (stepEncoding (F := F) ek ec) finEncodingBoolBool (full alphabet solve) :=
  MachineComposition.comp (projectionContextComputableInPolyTime ek ec)
    (IndependentProjectionLearningMachine.zeroFiberFullComputableInPolyTime ek ec alphabet solve hsolve)

noncomputable def rowComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (stepEncoding (F := F) ek ec) (rowEncoding (F := F) ek) (row alphabet solve) := by
  have hctx := projectionContextComputableInPolyTime (F := F) ek ec
  have hn := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime (FoldMachine.listEncoding ek) ec)
  have he := MachineComposition.comp hctx
    (IndependentProjectionLearningMachine.learnedComputableInPolyTime ek ec alphabet solve hsolve)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn he

noncomputable def advanceComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (stepEncoding (F := F) ek ec) (stateEncoding (F := F) ek ec)
      (advance alphabet solve) := by
  let er := FoldMachine.listEncoding (rowEncoding (F := F) ek)
  let en := FoldMachine.listEncoding ek
  have hk := productFirstTotalComputableInPolyTime ek (stateEncoding (F := F) ek ec)
  have hs := productSecondTotalComputableInPolyTime ek (stateEncoding (F := F) ek ec)
  have hn := MachineComposition.comp hs (productFirstTotalComputableInPolyTime en (ProductMachine.encoding er ec))
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime en (ProductMachine.encoding er ec))
  have hr := MachineComposition.comp ht (productFirstTotalComputableInPolyTime er ec)
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime er ec)
  have hsingle := MachineComposition.comp hk (FoldMachine.singletonComputableInPolyTime ek)
  have hadd := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hsingle)
    (FoldMachine.appendComputableInPolyTime ek)
  have hy := fanoutComputableInPolyTime ProductMachine.Symbol.separator hadd ht
  have hrow := MachineComposition.comp (rowComputableInPolyTime ek ec alphabet solve hsolve)
    (FoldMachine.singletonComputableInPolyTime (rowEncoding (F := F) ek))
  have hrows := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrow hr)
    (FoldMachine.appendComputableInPolyTime (rowEncoding (F := F) ek))
  have hno := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hc)
  simpa only [advance,Function.comp_def,List.singleton_append] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
      (fullComputableInPolyTime ek ec alphabet solve hsolve) hy hno

theorem advance_context (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) : (advance alphabet solve data).2.2=data.2.2.2 := by
  unfold advance
  split <;> rfl

theorem advance_counts (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) :
    (advance alphabet solve data).1.length+(advance alphabet solve data).2.1.length=
      data.2.1.length+data.2.2.1.length+1 := by
  unfold advance
  split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

end ImpDichotomy.Complexity.IndependentCoordinateMachine

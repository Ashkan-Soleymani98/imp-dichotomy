import ImpDichotomy.Complexity.MachineKernelBasis
import ImpDichotomy.LinearAlgebra.ReducedEchelon

/-! # Actual polynomial-time reduced rational row echelon form

The machine computes the checked kernel projection on unit columns, then
forms each pivot row of I-P using binary coordinate lookups and normalized
subtraction. Every growing object stays on stacks; existing unconditional
kernel and list-map certificates account for all intermediate sizes.
-/

namespace ImpDichotomy.Complexity.ReducedRowReductionMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev RowData := List RationalCoefficient
abbrev MatrixData := List RowData

def matrixEncoding : FinEncoding MatrixData := RowReductionMachine.encoding

def lookupRow (pair : ℕ × MatrixData) : RowData := pair.2[pair.1]?.getD []

noncomputable def lookupRowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool matrixEncoding)
      RationalRowMachine.encoding lookupRow := by
  have hi := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool matrixEncoding)
    (ListIndexMachine.computableInPolyTime RationalRowMachine.encoding)
  simpa only [Function.comp_def, lookupRow] using
    MachineComposition.comp hi (optionGetDComputableInPolyTime RationalRowMachine.encoding [])

def entry (pair : Unit × (ℕ × (ℕ × MatrixData))) : RationalCoefficient :=
  NormalizedFractionMachine.sub (UnitVectorMachine.entry ((),(pair.2.1,pair.2.2.1)),
    IndexedPolynomialMachine.lookupValue (pair.2.2.1,lookupRow (pair.2.1,pair.2.2.2)))

def contextEncoding : FinEncoding (ℕ × MatrixData) :=
  ProductMachine.encoding finEncodingNatBool matrixEncoding

def entryEncoding : FinEncoding (Unit × (ℕ × (ℕ × MatrixData))) :=
  ProductMachine.encoding (singletonEncoding Unit) (ProductMachine.encoding finEncodingNatBool contextEncoding)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime entryEncoding RawFractionMachine.encoding entry := by
  let ec := ProductMachine.encoding finEncodingNatBool contextEncoding
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding Unit) ec
  have hj := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hctx := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hp := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime finEncodingNatBool matrixEncoding)
  have hm := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime finEncodingNatBool matrixEncoding)
  have hunit := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      (constantEncodedComputableInPolyTime entryEncoding (singletonEncoding Unit) ())
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hp))
    UnitVectorMachine.entryComputableInPolyTime
  have hcolumn := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hm)
    lookupRowComputableInPolyTime
  have hvalue := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hcolumn)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  simpa only [Function.comp_def, entry, entryEncoding, ec] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hunit hvalue)
    NormalizedFractionMachine.subComputableInPolyTime

def row (pair : List Unit × (ℕ × MatrixData)) : RowData :=
  IndexedContextMapMachine.mapFrom entry pair.2 0 pair.1

noncomputable def rowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding contextEncoding)
      RationalRowMachine.encoding row :=
  IndexedContextMapMachine.computableInPolyTime (singletonEncoding Unit) RawFractionMachine.encoding
    contextEncoding entry entryComputableInPolyTime

def pivot (pair : RowInsertionMachine.PivotData × (List Unit × MatrixData)) : RowInsertionMachine.PivotData :=
  (pair.1.1,row (pair.2.1,(pair.1.1,pair.2.2)))

noncomputable def pivotComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.pivotEncoding
      (ProductMachine.encoding UnitVectorMachine.columnsEncoding matrixEncoding))
      RowInsertionMachine.pivotEncoding pivot := by
  let ec := ProductMachine.encoding UnitVectorMachine.columnsEncoding matrixEncoding
  have hb := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding ec
  have hp := MachineComposition.comp hb
    (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hctx := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding ec
  have hc := MachineComposition.comp hctx
    (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding matrixEncoding)
  have hm := MachineComposition.comp hctx
    (productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding matrixEncoding)
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hm)) rowComputableInPolyTime
  simpa only [Function.comp_def, pivot, ec] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hr

def reduce (pair : List Unit × MatrixData) : List RowInsertionMachine.PivotData :=
  (RowReductionMachine.reduce pair.2).map (fun b => pivot (b,(pair.1,KernelBasisMachine.spanning pair)))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime KernelBasisMachine.encoding RowInsertionMachine.basisEncoding reduce := by
  have hc := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding matrixEncoding
  have hm := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding matrixEncoding
  have hb := MachineComposition.comp hm RowReductionMachine.computableInPolyTime
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc KernelBasisMachine.spanningComputableInPolyTime
  have hmap := encodedListMapWithContextComputableInPolyTime RowInsertionMachine.pivotEncoding
    RowInsertionMachine.pivotEncoding (ProductMachine.encoding UnitVectorMachine.columnsEncoding matrixEncoding)
    pivot pivotComputableInPolyTime
  simpa only [Function.comp_def, reduce] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hctx) hmap

theorem lookupRow_ofFn {n : ℕ} (f : Fin n → RowData) (i : Fin n) :
    lookupRow (i.val,List.ofFn f) = f i := by simp [lookupRow,i.isLt]

theorem row_canonical {n : ℕ} (rows : List (Row n)) (p : Fin n) :
    row (List.replicate n (), (p.val, (kernelRows rows).map RationalRowMachine.canonicalRow)) =
      RationalRowMachine.canonicalRow (reducedRow (rowReduce rows) p) := by
  rw [row, ← List.ofFn_const n (), RationalRowMachine.mapFrom_ofFn]
  change _ = List.ofFn (fun j => RationalCoefficient.ofRat (reducedRow (rowReduce rows) p j))
  apply congrArg List.ofFn
  funext j
  simp only [entry,Nat.zero_add]
  have hc : lookupRow (j.val,(kernelRows rows).map RationalRowMachine.canonicalRow) =
      RationalRowMachine.canonicalRow (kernelProjection (rowReduce rows) (Pi.single j 1)) := by
    simpa only [kernelRows,List.map_map,Function.comp_def,← List.ofFn_eq_map,List.map_ofFn] using
      lookupRow_ofFn (fun i => RationalRowMachine.canonicalRow (kernelProjection (rowReduce rows) (Pi.single i 1))) j
  rw [hc,RationalRowMachine.lookup_canonicalRow,NormalizedFractionMachine.sub_eq_ofRat]
  have hu : (UnitVectorMachine.entry ((),(j.val,p.val))).value = (Pi.single j (1 : ℚ) : Row n) p := by
    by_cases h : j = p
    · subst p
      simp [UnitVectorMachine.entry,RationalCoefficient.rawOne,RationalCoefficient.value]
    · have hv : j.val ≠ p.val := fun heq => h (Fin.ext heq)
      simp [UnitVectorMachine.entry,hv,Ne.symm h,RationalCoefficient.rawZero]
  rw [hu,RationalCoefficient.value_ofRat]
  rfl

theorem reduce_canonical {n : ℕ} (rows : List (Row n)) :
    reduce (List.replicate n (),rows.map RationalRowMachine.canonicalRow) =
      RowInsertionMachine.canonicalBasis (reducedRowReduce rows) := by
  rw [reduce,RowReductionMachine.reduce_canonical,KernelBasisMachine.spanning_canonical]
  simp only [RowInsertionMachine.canonicalBasis,List.map_map,Function.comp_def,pivot,
    RowInsertionMachine.canonicalPivot,row_canonical,reducedRowReduce,reducedBasis,reducedPivot]
  exact (List.attach_map_val (l := rowReduce rows)
    (f := fun b => (b.pivot.val,RationalRowMachine.canonicalRow (reducedRow (rowReduce rows) b.pivot)))).symm

end ImpDichotomy.Complexity.ReducedRowReductionMachine

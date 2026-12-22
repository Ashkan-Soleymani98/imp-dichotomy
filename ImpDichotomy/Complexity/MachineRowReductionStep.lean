import ImpDichotomy.Complexity.MachineRowInsertion
import ImpDichotomy.Complexity.MachineFoldFromInitial
import ImpDichotomy.Complexity.MachineEncodedListReverse
import ImpDichotomy.Complexity.MachineNatEquality

/-! # Actual outer row-reduction step with explicit dimensions

The finite program canonicalizes the incoming row and keeps its explicit
coordinate list on a stack. A width change restarts the basis, giving a total
program on arbitrary ragged lists. On uniform matrices this is the ordinary
Gaussian insertion loop. Every scalar, shape and list operation is a checked
finite TM2 program.
-/

namespace ImpDichotomy.Complexity.RowReductionMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev Coefficient := RationalCoefficient
abbrev RowData := List Coefficient
abbrev State := List Unit × List RowInsertionMachine.PivotData

def rowEncoding : FinEncoding RowData := RationalRowMachine.encoding
def columnsEncoding : FinEncoding (List Unit) := FoldMachine.listEncoding (singletonEncoding Unit)
def stateEncoding : FinEncoding State := ProductMachine.encoding columnsEncoding RowInsertionMachine.basisEncoding

def canonicalize (row : RowData) : RowData := row.map NormalizedFractionMachine.normalize

def columns (row : RowData) : List Unit := row.map (fun _ => ())

def step (pair : RowData × State) : State :=
  (columns pair.1, RowInsertionMachine.insert
    (if pair.1.length = pair.2.1.length then pair.2.2 else []) (canonicalize pair.1))

noncomputable def canonicalizeComputableInPolyTime :
    TM2ComputableInPolyTime rowEncoding rowEncoding canonicalize :=
  encodedListMapComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    NormalizedFractionMachine.normalize NormalizedFractionMachine.computableInPolyTime

noncomputable def columnsComputableInPolyTime :
    TM2ComputableInPolyTime rowEncoding columnsEncoding columns :=
  encodedListMapComputableInPolyTime RawFractionMachine.encoding (singletonEncoding Unit)
    (fun _ => ()) (constantEncodedComputableInPolyTime RawFractionMachine.encoding (singletonEncoding Unit) ())

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding rowEncoding stateEncoding) stateEncoding step := by
  let ein := ProductMachine.encoding rowEncoding stateEncoding
  have hr := productFirstTotalComputableInPolyTime rowEncoding stateEncoding
  have hs := productSecondTotalComputableInPolyTime rowEncoding stateEncoding
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime columnsEncoding RowInsertionMachine.basisEncoding)
  have hb := MachineComposition.comp hs (productSecondTotalComputableInPolyTime columnsEncoding RowInsertionMachine.basisEncoding)
  have hrowlen := MachineComposition.comp hr (ListLengthMachine.computableInPolyTime RawFractionMachine.encoding)
  have hcolslen := MachineComposition.comp hc (ListLengthMachine.computableInPolyTime (singletonEncoding Unit))
  have hequal := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrowlen hcolslen)
    natEqualityComputableInPolyTime
  have hempty := constantEncodedComputableInPolyTime ein RowInsertionMachine.basisEncoding []
  have hbase := ConditionalMachine.branchComputableInPolyTime ein RowInsertionMachine.basisEncoding .separator hequal hb hempty
  have hcanon := MachineComposition.comp hr canonicalizeComputableInPolyTime
  have hinsert := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbase hcanon)
    RowInsertionMachine.computableInPolyTime
  have hcolumns := MachineComposition.comp hr columnsComputableInPolyTime
  simpa only [Function.comp_def, step, ein, stateEncoding, decide_eq_true_eq] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hcolumns hinsert

@[simp] theorem columns_eq_replicate (row : RowData) : columns row = List.replicate row.length () :=
  List.map_const'

@[simp] theorem canonicalize_length (row : RowData) : (canonicalize row).length = row.length := List.length_map _

@[simp] theorem canonicalize_canonicalRow {n : ℕ} (r : Row n) :
    canonicalize (RationalRowMachine.canonicalRow r) = RationalRowMachine.canonicalRow r := by
  unfold canonicalize RationalRowMachine.canonicalRow
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg RationalCoefficient.ofRat (RationalCoefficient.value_ofRat (r i))

theorem canonicalize_rowData (row : RowData) :
    canonicalize row = RationalRowMachine.canonicalRow (RationalRowMachine.rowValues row) := by
  unfold canonicalize RationalRowMachine.canonicalRow
  rw [← List.ofFn_getElem_eq_map]
  rfl

theorem step_canonical {n : ℕ} (r : Row n) (bs : List (PivotRow n)) :
    step (RationalRowMachine.canonicalRow r,
      (List.replicate n (), RowInsertionMachine.canonicalBasis bs)) =
      (List.replicate n (), RowInsertionMachine.canonicalBasis (insertRow bs r)) := by
  rw [step, columns_eq_replicate, canonicalize_canonicalRow]
  simp only [RationalRowMachine.canonicalRow, List.length_ofFn, List.length_replicate, ↓reduceIte]
  exact congrArg (fun basis => (List.replicate n (),basis)) (RowInsertionMachine.insert_canonical bs r)

end ImpDichotomy.Complexity.RowReductionMachine

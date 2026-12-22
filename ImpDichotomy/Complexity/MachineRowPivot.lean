import ImpDichotomy.Complexity.MachineRationalRows
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.LinearAlgebra.Echelon

/-! # Actual first-nonzero pivot selection and row normalization

The generic indexed map places binary indices beside row entries. A checked
first-match search tests the numerator for zero and retains the first value.
Normalization divides every row entry by that selected value. Its Boolean
flag represents the zero-row case; no natural number or rational value is
kept in finite control.
-/

namespace ImpDichotomy.Complexity.RowPivotMachine

open Turing Computability MachineComposition

abbrev Coefficient := RationalCoefficient
abbrev Selected := ℕ × Coefficient

def selectedEncoding : FinEncoding Selected := ProductMachine.encoding finEncodingNatBool RawFractionMachine.encoding
def resultEncoding : FinEncoding (Bool × Selected) := FindFirstMachine.resultEncoding selectedEncoding

def indexEntry (pair : Coefficient × (ℕ × Unit)) : Selected := (pair.2.1, pair.1)

def indexed (row : List Coefficient) : List Selected := IndexedContextMapMachine.mapFrom indexEntry () 0 row

noncomputable def indexedComputableInPolyTime :
    TM2ComputableInPolyTime RationalRowMachine.encoding (FoldMachine.listEncoding selectedEncoding) indexed := by
  let eu := singletonEncoding Unit
  let ei := ProductMachine.encoding finEncodingNatBool eu
  have hc := productFirstTotalComputableInPolyTime RawFractionMachine.encoding ei
  have hctx := productSecondTotalComputableInPolyTime RawFractionMachine.encoding ei
  have hn := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime finEncodingNatBool eu)
  have he : TM2ComputableInPolyTime (ProductMachine.encoding RawFractionMachine.encoding ei) selectedEncoding indexEntry :=
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hc
  have hm := IndexedContextMapMachine.computableInPolyTime RawFractionMachine.encoding selectedEncoding eu indexEntry he
  have hi := idComputableInPolyTime RationalRowMachine.encoding
  have hu := constantEncodedComputableInPolyTime RationalRowMachine.encoding eu ()
  simpa only [Function.comp_def, indexed] using MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hi hu) hm

def nonzero (pair : Selected) : Bool := decide (pair.2.numerator ≠ 0)

def find (row : List Coefficient) : Bool × Selected :=
  FindFirstMachine.select nonzero (0, .rawZero) (indexed row)

noncomputable def findComputableInPolyTime :
    TM2ComputableInPolyTime RationalRowMachine.encoding resultEncoding find := by
  have hp := MachineComposition.comp
    (productSecondTotalComputableInPolyTime finEncodingNatBool RawFractionMachine.encoding)
    RawFractionZeroMachine.computableInPolyTime
  simpa only [Function.comp_def, find] using MachineComposition.comp indexedComputableInPolyTime
    (FindFirstMachine.computableInPolyTime selectedEncoding (0, .rawZero) nonzero hp)

def normalizedEncoding : FinEncoding (Bool × (ℕ × List Coefficient)) :=
  ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding finEncodingNatBool RationalRowMachine.encoding)

def normalize (row : List Coefficient) : Bool × (ℕ × List Coefficient) :=
  let selected := find row
  (selected.1, (selected.2.1, RationalRowMachine.divide (row, selected.2.2)))

noncomputable def normalizeComputableInPolyTime :
    TM2ComputableInPolyTime RationalRowMachine.encoding normalizedEncoding normalize := by
  have hf := MachineComposition.comp findComputableInPolyTime
    (productFirstTotalComputableInPolyTime finEncodingBoolBool selectedEncoding)
  have hv := MachineComposition.comp findComputableInPolyTime
    (productSecondTotalComputableInPolyTime finEncodingBoolBool selectedEncoding)
  have hi := MachineComposition.comp hv (productFirstTotalComputableInPolyTime finEncodingNatBool RawFractionMachine.encoding)
  have hc := MachineComposition.comp hv (productSecondTotalComputableInPolyTime finEncodingNatBool RawFractionMachine.encoding)
  have hr := MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime RationalRowMachine.encoding) hc) RationalRowMachine.divideComputableInPolyTime
  simpa only [Function.comp_def, normalize, normalizedEncoding] using
    fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hf
      (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hi hr)

@[simp] theorem indexed_canonicalRow {n : ℕ} (r : LinearAlgebra.Row n) :
    indexed (RationalRowMachine.canonicalRow r) =
      List.ofFn (fun i => (i.val, RationalCoefficient.ofRat (r i))) := by
  unfold indexed RationalRowMachine.canonicalRow
  rw [RationalRowMachine.mapFrom_ofFn]
  simp only [indexEntry, Nat.zero_add]

theorem find_canonicalRow {n : ℕ} (r : LinearAlgebra.Row n) (hr : r ≠ 0) :
    find (RationalRowMachine.canonicalRow r) =
      (true, ((LinearAlgebra.normalizeRow r hr).pivot.val,
        RationalCoefficient.ofRat (r (LinearAlgebra.normalizeRow r hr).pivot))) := by
  rw [find, indexed_canonicalRow]
  apply FindFirstMachine.select_first_ofFn
  · exact decide_eq_true (Rat.num_ne_zero.mpr (LinearAlgebra.normalizeRow_pivot_ne_zero r hr))
  · intro i hi
    change decide ((r i).num ≠ 0) = false
    simp only [LinearAlgebra.row_zero_before_normalize r hr i hi, Rat.num_zero, ne_eq,
      not_true_eq_false, decide_false]

theorem normalize_canonicalRow {n : ℕ} (r : LinearAlgebra.Row n) (hr : r ≠ 0) :
    normalize (RationalRowMachine.canonicalRow r) =
      (true, ((LinearAlgebra.normalizeRow r hr).pivot.val,
        RationalRowMachine.canonicalRow (LinearAlgebra.normalizeRow r hr).row)) := by
  rw [normalize, find_canonicalRow r hr]
  apply congrArg (fun row : List Coefficient => (true, ((LinearAlgebra.normalizeRow r hr).pivot.val, row)))
  unfold RationalRowMachine.divide RationalRowMachine.canonicalRow
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change NormalizedFractionMachine.div (RationalCoefficient.ofRat (r i),
    RationalCoefficient.ofRat (r (LinearAlgebra.normalizeRow r hr).pivot)) = _
  rw [NormalizedFractionMachine.div_eq_ofRat]
  simp only [RationalCoefficient.value_ofRat, LinearAlgebra.normalizeRow_row, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  congr 1
  ring

theorem find_zero (n : ℕ) : find (RationalRowMachine.canonicalRow (0 : LinearAlgebra.Row n)) = (false, (0, .rawZero)) := by
  rw [find, indexed_canonicalRow]
  apply FindFirstMachine.select_all_false
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  rfl

end ImpDichotomy.Complexity.RowPivotMachine

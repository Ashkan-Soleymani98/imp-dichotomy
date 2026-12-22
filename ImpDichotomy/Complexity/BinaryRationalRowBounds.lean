import ImpDichotomy.Complexity.BinaryRowInsertion
import ImpDichotomy.LinearAlgebra.CancellationBitBounds

/-! # Exact row-data semantics and canonical width bounds

These lemmas also cover unnormalized input fraction records. Zero padding
makes dynamic lookup total. Cancellation outputs canonical records, so common
integer-denominator bounds apply directly to the words stored by the machine.
-/

namespace ImpDichotomy.Complexity.RationalRowMachine

open Turing Computability
open LinearAlgebra

def rowValues (row : List Coefficient) : Row row.length := fun i => (row.get i).value

def paddedValues (row : List Coefficient) (n : ℕ) : Row n :=
  fun i => (IndexedPolynomialMachine.lookupValue (i.val, row)).value

theorem cancelAt_values (row basis : List Coefficient) (pivot : ℕ) :
    cancelAt (row, (pivot, basis)) = canonicalRow (fun i : Fin row.length =>
      (row.get i).value - (IndexedPolynomialMachine.lookupValue (pivot, row)).value * paddedValues basis row.length i) := by
  unfold cancelAt cancel
  have hm := mapFrom_ofFn cancelEntry (IndexedPolynomialMachine.lookupValue (pivot, row), basis) 0 row.length row.get
  rw [List.ofFn_get] at hm
  rw [hm]
  unfold canonicalRow
  apply congrArg List.ofFn
  funext i
  simp only [cancelEntry, Nat.zero_add, NormalizedFractionMachine.sub_eq_ofRat,
    NormalizedFractionMachine.value_mul, paddedValues]

@[simp] theorem cancelAt_length (row basis : List Coefficient) (pivot : ℕ) :
    (cancelAt (row, (pivot, basis))).length = row.length := by
  rw [cancelAt_values]
  exact List.length_ofFn

/-- A canonical rational value never has larger numerator or denominator than
its possibly unreduced positive-denominator record. -/
theorem value_num_abs_le (a : Coefficient) : a.value.num.natAbs ≤ a.numerator.natAbs :=
  NormalizedFractionMachine.numerator_abs_le a

theorem value_den_le (a : Coefficient) : a.value.den ≤ a.denominator :=
  NormalizedFractionMachine.denominator_le a

theorem value_entry_magnitudes (a : Coefficient) (N : ℕ)
    (h : (RawFractionMachine.encode a).length ≤ N) :
    a.value.num.natAbs ≤ 2^N ∧ a.value.den ≤ 2^N := by
  rw [RawFractionMachine.encode_length] at h
  have hn : a.numerator.natAbs ≤ 2^N := (Nat.size_le.mp (by omega : a.numerator.natAbs.size ≤ N)).le
  have hd : a.denominator ≤ 2^N := (Nat.size_le.mp (by omega : a.denominator.size ≤ N)).le
  exact ⟨(value_num_abs_le a).trans hn, (value_den_le a).trans hd⟩

theorem rowValues_magnitudes (row : List Coefficient) (N : ℕ)
    (hrow : (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ N) (i : Fin row.length) :
    (rowValues row i).num.natAbs ≤ 2^N ∧ (rowValues row i).den ≤ 2^N := by
  apply value_entry_magnitudes
  exact (FoldMachine.item_length_le_encodeList_length RawFractionMachine.encoding row _ (List.get_mem row i)).trans hrow

theorem paddedValues_magnitudes (row : List Coefficient) (N n : ℕ)
    (hrow : (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ N) (i : Fin n) :
    (paddedValues row n i).num.natAbs ≤ 2^N ∧ (paddedValues row n i).den ≤ 2^N := by
  unfold paddedValues IndexedPolynomialMachine.lookupValue
  cases hlookup : row[i.val]? with
  | none => simp only [Option.getD_none, RationalCoefficient.value_rawZero, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
            exact ⟨Nat.zero_le _, Nat.one_le_two_pow⟩
  | some a =>
    simp only [Option.getD_some]
    apply value_entry_magnitudes
    exact (FoldMachine.item_length_le_encodeList_length RawFractionMachine.encoding row a
      (List.mem_of_getElem? hlookup)).trans hrow

theorem canonicalRow_encoded_length_le {n : ℕ} (r : Row n) (bound : ℕ)
    (h : ∀ i, (RawFractionMachine.encode (RationalCoefficient.ofRat (r i))).length ≤ bound) :
    (FoldMachine.encodeList RawFractionMachine.encoding (canonicalRow r)).length ≤ n*(bound+1) := by
  have hh := FoldMachine.encodeList_map_length_le RawFractionMachine.encoding
    (fun i : Fin n => RationalCoefficient.ofRat (r i)) (List.finRange n) bound (fun i _ => h i)
  simpa only [canonicalRow, List.ofFn_eq_map, List.length_finRange] using hh

theorem indexed_rowData (row : List Coefficient) :
    RowPivotMachine.indexed row = List.ofFn (fun i : Fin row.length => (i.val, row.get i)) := by
  unfold RowPivotMachine.indexed
  have h := mapFrom_ofFn RowPivotMachine.indexEntry () 0 row.length row.get
  rw [List.ofFn_get] at h
  simpa only [RowPivotMachine.indexEntry, Nat.zero_add] using h

theorem find_rowData_nonzero (row : List Coefficient) (hr : rowValues row ≠ 0) :
    RowPivotMachine.find row = (true, ((normalizeRow (rowValues row) hr).pivot.val,
      row.get (normalizeRow (rowValues row) hr).pivot)) := by
  rw [RowPivotMachine.find, indexed_rowData]
  apply FindFirstMachine.select_first_ofFn
  · change decide ((row.get (normalizeRow (rowValues row) hr).pivot).numerator ≠ 0) = true
    apply decide_eq_true
    intro hz
    exact normalizeRow_pivot_ne_zero (rowValues row) hr
      ((RationalCoefficient.value_eq_zero_iff _).mpr hz)
  · intro i hi
    have hz : (row.get i).numerator = 0 := (RationalCoefficient.value_eq_zero_iff _).mp
      (row_zero_before_normalize (rowValues row) hr i hi)
    simp only [RowPivotMachine.nonzero, hz, ne_eq, not_true_eq_false, decide_false]

theorem find_rowData_zero (row : List Coefficient) (hr : rowValues row = 0) :
    RowPivotMachine.find row = (false, (0, .rawZero)) := by
  rw [RowPivotMachine.find, indexed_rowData]
  apply FindFirstMachine.select_all_false
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hz : (row.get i).numerator = 0 := (RationalCoefficient.value_eq_zero_iff _).mp (congrFun hr i)
  simp only [RowPivotMachine.nonzero, hz, ne_eq, not_true_eq_false, decide_false]

theorem normalize_rowData_nonzero (row : List Coefficient) (hr : rowValues row ≠ 0) :
    RowPivotMachine.normalize row = (true, ((normalizeRow (rowValues row) hr).pivot.val,
      canonicalRow (normalizeRow (rowValues row) hr).row)) := by
  rw [RowPivotMachine.normalize, find_rowData_nonzero row hr]
  apply congrArg (fun rs : List Coefficient => (true, ((normalizeRow (rowValues row) hr).pivot.val, rs)))
  change row.map (fun a => NormalizedFractionMachine.div
    (a, row.get (normalizeRow (rowValues row) hr).pivot)) =
      List.ofFn (fun i => RationalCoefficient.ofRat ((normalizeRow (rowValues row) hr).row i))
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  change NormalizedFractionMachine.div (row.get i, row.get (normalizeRow (rowValues row) hr).pivot) = _
  rw [NormalizedFractionMachine.div_eq_ofRat]
  change RationalCoefficient.ofRat (rowValues row i / rowValues row (normalizeRow (rowValues row) hr).pivot) = _
  simp only [normalizeRow_row, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  congr 1
  ring

theorem normalize_index_lt (row : List Coefficient) (h : (RowPivotMachine.normalize row).1 = true) :
    (RowPivotMachine.normalize row).2.1 < row.length := by
  by_cases hr : rowValues row = 0
  · have hf := find_rowData_zero row hr
    rw [RowPivotMachine.normalize, hf] at h
    exact False.elim (Bool.noConfusion h)
  · rw [normalize_rowData_nonzero row hr]
    exact (normalizeRow (rowValues row) hr).pivot.isLt

theorem commonRowBound_normalize_length {n E : ℕ} (r : Row n) (hr : r ≠ 0)
    (h : HasCommonRowBound r E) (j : Fin n) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat ((normalizeRow r hr).row j))).length ≤ 2*E+4 := by
  obtain ⟨D, hDpos, _hD, N, hN, hrep⟩ := h
  have hDn : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hNp : N (normalizeRow r hr).pivot ≠ 0 := by
    intro hz
    have hp := hrep (normalizeRow r hr).pivot
    rw [hz, Int.cast_zero, zero_div] at hp
    exact normalizeRow_pivot_ne_zero r hr hp
  have hNpQ : (N (normalizeRow r hr).pivot : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hNp
  have heq : (normalizeRow r hr).row j = (N j : ℚ)/(N (normalizeRow r hr).pivot : ℚ) := by
    rw [normalizeRow_row]
    change (r (normalizeRow r hr).pivot)⁻¹ * r j = _
    rw [hrep j, hrep (normalizeRow r hr).pivot]
    field_simp
  rw [heq]
  exact rational_ratio_canonical_length _ _ hNp E (hN j) (hN _)

end ImpDichotomy.Complexity.RationalRowMachine

import ImpDichotomy.Complexity.BinaryRationalRowBounds

/-! # Common denominators for arbitrary row-data cancellation chains

Representations extend by zero outside the explicit row, so arbitrary binary
pivot indices are covered. The denominator is a proof witness, not machine
control or an arithmetic oracle. A cancellation increases the common width
by a sum of the two input widths plus one.
-/

namespace ImpDichotomy.Complexity.RationalRowMachine

open Turing Computability LinearAlgebra

def dataValue (row : List Coefficient) (i : ℕ) : ℚ := (IndexedPolynomialMachine.lookupValue (i, row)).value

def HasCommonDataBound (row : List Coefficient) (E : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2^E ∧ ∃ N : ℕ → ℤ,
    (∀ i, (N i).natAbs ≤ 2^E) ∧ ∀ i, dataValue row i = (N i : ℚ)/(D : ℚ)

theorem dataValue_inside (row : List Coefficient) (i : ℕ) (hi : i < row.length) :
    dataValue row i = (row.get ⟨i, hi⟩).value := by
  exact congrArg RationalCoefficient.value (IndexedPolynomialMachine.lookupValue_fin row ⟨i, hi⟩)

theorem dataValue_outside (row : List Coefficient) (i : ℕ) (hi : row.length ≤ i) : dataValue row i = 0 := by
  simp only [dataValue, IndexedPolynomialMachine.lookupValue, List.getElem?_eq_none hi, Option.getD_none,
    RationalCoefficient.value_rawZero]

theorem commonDataBound_of_commonRowBound (row : List Coefficient) (E : ℕ)
    (h : HasCommonRowBound (rowValues row) E) : HasCommonDataBound row E := by
  obtain ⟨D, hDpos, hD, N, hN, hrep⟩ := h
  refine ⟨D, hDpos, hD, fun i => if hi : i < row.length then N ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hN _
    · exact Nat.zero_le _
  · intro i
    dsimp only
    by_cases hi : i < row.length
    · rw [dif_pos hi, dataValue_inside row i hi]
      exact hrep ⟨i, hi⟩
    · rw [dif_neg hi, dataValue_outside row i (Nat.not_lt.mp hi), Int.cast_zero, zero_div]

theorem commonDataBound_of_encoded_length (row : List Coefficient) (N : ℕ)
    (h : (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ N) :
    HasCommonDataBound row (N*(row.length+1)) := by
  apply commonDataBound_of_commonRowBound
  exact commonRowBound_of_entry_bounds (rowValues row) N
    (fun i => (rowValues_magnitudes row N h i).1) (fun i => (rowValues_magnitudes row N h i).2)

theorem commonDataBound_to_commonRowBound (row : List Coefficient) (E : ℕ)
    (h : HasCommonDataBound row E) : HasCommonRowBound (rowValues row) E := by
  obtain ⟨D, hDpos, hD, N, hN, hrep⟩ := h
  refine ⟨D, hDpos, hD, fun i => N i.val, fun i => hN _, ?_⟩
  intro i
  simpa only [dataValue_inside row i.val i.isLt] using hrep i.val

theorem dataValue_cancel_inside (row basis : List Coefficient) (pivot i : ℕ) (hi : i < row.length) :
    dataValue (cancelAt (row, (pivot, basis))) i =
      dataValue row i - dataValue row pivot * dataValue basis i := by
  rw [cancelAt_values]
  have hi' : i < (canonicalRow (fun j : Fin row.length => (row.get j).value -
      (IndexedPolynomialMachine.lookupValue (pivot, row)).value * paddedValues basis row.length j)).length := by
    simpa only [canonicalRow, List.length_ofFn] using hi
  rw [dataValue_inside _ i hi']
  simp only [canonicalRow, List.get_eq_getElem, List.getElem_ofFn, RationalCoefficient.value_ofRat]
  rw [dataValue_inside row i hi]
  rfl

theorem commonDataBound_cancel {E W : ℕ} (row basis : List Coefficient) (pivot : ℕ)
    (hr : HasCommonDataBound row E) (hb : HasCommonDataBound basis W) :
    HasCommonDataBound (cancelAt (row, (pivot, basis))) (E+W+1) := by
  obtain ⟨D, hDpos, hD, N, hN, hrep⟩ := hr
  obtain ⟨M, hMpos, hM, Z, hZ, hbase⟩ := hb
  have hDm : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hMm : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  refine ⟨D*M, Nat.mul_pos hDpos hMpos, ?_,
    fun i => if i < row.length then N i*(M:ℤ) - N pivot*Z i else 0, ?_, ?_⟩
  · calc
      D*M ≤ 2^E*2^W := Nat.mul_le_mul hD hM
      _ = 2^(E+W) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  · intro i
    dsimp only
    split
    · calc
        (N i*(M:ℤ) - N pivot*Z i).natAbs ≤ (N i*(M:ℤ)).natAbs + (N pivot*Z i).natAbs := Int.natAbs_sub_le _ _
        _ = (N i).natAbs*M + (N pivot).natAbs*(Z i).natAbs := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ 2^E*2^W + 2^E*2^W := Nat.add_le_add (Nat.mul_le_mul (hN _) hM) (Nat.mul_le_mul (hN _) (hZ _))
        _ = _ := by rw [pow_add, pow_one, pow_add]; omega
    · exact Nat.zero_le _
  · intro i
    dsimp only
    by_cases hi : i < row.length
    · rw [if_pos hi, dataValue_cancel_inside row basis pivot i hi, hrep i, hrep pivot, hbase i]
      push_cast
      field_simp
    · rw [if_neg hi, Int.cast_zero, zero_div]
      exact dataValue_outside _ i (by rw [cancelAt_length]; exact Nat.not_lt.mp hi)

/-- Widen a representation without changing its denominator or numerators. -/
theorem commonDataBound_mono {E F : ℕ} (row : List Coefficient) (h : HasCommonDataBound row E)
    (hle : E ≤ F) : HasCommonDataBound row F := by
  obtain ⟨D, hDpos, hD, N, hN, hrep⟩ := h
  have hp : 2^E ≤ 2^F := Nat.pow_le_pow_right (by decide) hle
  exact ⟨D, hDpos, hD.trans hp, N, fun i => (hN i).trans hp, hrep⟩

def IsCanonicalData (row : List Coefficient) : Prop :=
  ∀ a ∈ row, a = RationalCoefficient.ofRat a.value

theorem canonicalRow_isCanonical {n : ℕ} (r : Row n) : IsCanonicalData (canonicalRow r) := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  rw [RationalCoefficient.value_ofRat]

theorem cancelAt_isCanonical (row basis : List Coefficient) (pivot : ℕ) :
    IsCanonicalData (cancelAt (row, (pivot, basis))) := by
  rw [cancelAt_values]
  exact canonicalRow_isCanonical _

theorem commonDataBound_encoded_length (row : List Coefficient) (E : ℕ)
    (h : HasCommonDataBound row E) (hc : IsCanonicalData row) :
    (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ row.length*(2*E+5) := by
  obtain ⟨D, hDpos, hD, N, hN, hrep⟩ := h
  have helement (a : Coefficient) (ha : a ∈ row) :
      (RawFractionMachine.encode a).length ≤ 2*E+4 := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    have hv := hrep i.val
    rw [dataValue_inside row i.val i.isLt, hi] at hv
    rw [hc a ha, hv]
    exact rational_ratio_canonical_length _ _ (Int.natCast_ne_zero.mpr hDpos.ne') E (hN i.val)
      (by simpa only [Int.natAbs_natCast] using hD)
  have hh := FoldMachine.encodeList_map_length_le RawFractionMachine.encoding id row (2*E+4)
    (fun a ha => helement a ha)
  simpa only [List.map_id, show 2*E+4+1 = 2*E+5 by omega] using hh

theorem normalized_pivot_encoded_length (row : List Coefficient) (E F N : ℕ)
    (hcommon : HasCommonDataBound row E) (hEF : E ≤ F) (hlen : row.length ≤ N)
    (hflag : (RowPivotMachine.normalize row).1 = true) :
    (RowInsertionMachine.pivotEncoding.encode (RowPivotMachine.normalize row).2).length ≤
      N + N*(2*F+5)+1 := by
  have hr : rowValues row ≠ 0 := by
    intro hz
    have hf := find_rowData_zero row hz
    rw [RowPivotMachine.normalize, hf] at hflag
    exact Bool.noConfusion hflag
  have h := commonDataBound_to_commonRowBound row F (commonDataBound_mono row hcommon hEF)
  have heach := commonRowBound_normalize_length (rowValues row) hr h
  have hword := canonicalRow_encoded_length_le (normalizeRow (rowValues row) hr).row (2*F+4) heach
  have hi : (normalizeRow (rowValues row) hr).pivot.val.size ≤ N := by
    have hs : (normalizeRow (rowValues row) hr).pivot.val.size ≤ (normalizeRow (rowValues row) hr).pivot.val :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    exact hs.trans ((normalizeRow (rowValues row) hr).pivot.isLt.le.trans hlen)
  rw [normalize_rowData_nonzero row hr, RowInsertionMachine.pivotEncoding, ProductMachine.encoding_length]
  change (encodeNat (normalizeRow (rowValues row) hr).pivot.val).length +
    (FoldMachine.encodeList RawFractionMachine.encoding (canonicalRow (normalizeRow (rowValues row) hr).row)).length+1 ≤ _
  rw [PrefixCodec.encodeNat_length]
  have hm := Nat.mul_le_mul_right (2*F+5) hlen
  have hw : (FoldMachine.encodeList RawFractionMachine.encoding (canonicalRow (normalizeRow (rowValues row) hr).row)).length ≤
      N*(2*F+5) := by
    simpa only [show 2*F+4+1 = 2*F+5 by omega] using hword.trans hm
  omega

end ImpDichotomy.Complexity.RationalRowMachine

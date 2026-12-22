import ImpDichotomy.LinearAlgebra.EliminationBitBounds

/-! # Shared-denominator bounds for every cancellation residue

A cancellation is a linear operation on the current row. Tracking one common
integer denominator for the row, rather than separate reduced denominators,
makes its width increase additively at each cancellation. All representations
below bound the canonical rational result; the executable arithmetic remains
normalized.
-/

namespace ImpDichotomy.LinearAlgebra

open Complexity

/-- One shared positive denominator and integer numerators of bounded width. -/
def HasCommonRowBound {n : ℕ} (r : Row n) (width : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2^width ∧ ∃ N : Fin n → ℤ,
    (∀ j, (N j).natAbs ≤ 2^width) ∧ ∀ j, r j = (N j : ℚ) / (D : ℚ)

theorem commonRowBound_of_entry_bounds {n : ℕ} (r : Row n) (width : ℕ)
    (hnum : ∀ j, (r j).num.natAbs ≤ 2^width) (hden : ∀ j, (r j).den ≤ 2^width) :
    HasCommonRowBound r (width*(n+1)) := by
  let A : Matrix (Fin 1) (Fin n) ℚ := fun _ => r
  let zero : Fin 1 := ⟨0, by decide⟩
  refine ⟨matrixDenominator A, matrixDenominator_pos A, ?_, fun j => clearMatrix A zero j, ?_, ?_⟩
  · have h := matrixDenominator_bound A width (fun _ j => hden j)
    simp only [Nat.one_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left width (Nat.le_succ n)))
  · intro j
    simpa only [Nat.one_mul] using clearMatrix_entry_bound A width (fun _ j => hnum j) (fun _ j => hden j) zero j
  · intro j
    have hd : (matrixDenominator A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (matrixDenominator_pos A).ne'
    apply (eq_div_iff hd).mpr
    rw [clearMatrix_cast]
    exact mul_comm _ _

theorem commonRowBound_cancel {n E W : ℕ} (b : PivotRow n) (r : Row n)
    (hr : HasCommonRowBound r E) (hb : HasCommonRowBound b.row W) :
    HasCommonRowBound (cancelPivot b r) (E+W+1) := by
  obtain ⟨D, hDpos, hD, N, hN, hNr⟩ := hr
  obtain ⟨M, hMpos, hM, Z, hZ, hZb⟩ := hb
  have hDm : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hMm : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  refine ⟨D*M, Nat.mul_pos hDpos hMpos, ?_,
    fun j => N j * (M : ℤ) - N b.pivot * Z j, ?_, ?_⟩
  · calc
      D*M ≤ 2^E * 2^W := Nat.mul_le_mul hD hM
      _ = 2^(E+W) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  · intro j
    calc
      (N j * (M : ℤ) - N b.pivot * Z j).natAbs ≤
          (N j * (M : ℤ)).natAbs + (N b.pivot * Z j).natAbs := Int.natAbs_sub_le _ _
      _ = (N j).natAbs * M + (N b.pivot).natAbs * (Z j).natAbs := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ 2^E * 2^W + 2^E * 2^W := Nat.add_le_add (Nat.mul_le_mul (hN j) hM) (Nat.mul_le_mul (hN _) (hZ j))
      _ = 2^(E+W+1) := by rw [pow_add, pow_one, pow_add]; omega
  · intro j
    change r j - r b.pivot * b.row j = _
    rw [hNr j, hNr b.pivot, hZb j]
    push_cast
    field_simp

def cancelRows {n : ℕ} (bs : List (PivotRow n)) (r : Row n) : Row n :=
  bs.foldl (fun residue b => cancelPivot b residue) r

theorem commonRowBound_cancelRows {n E W : ℕ} (bs : List (PivotRow n)) (r : Row n)
    (hr : HasCommonRowBound r E) (hb : ∀ b ∈ bs, HasCommonRowBound b.row W) :
    HasCommonRowBound (cancelRows bs r) (E+bs.length*(W+1)) := by
  induction bs generalizing r E with
  | nil => simpa [cancelRows] using hr
  | cons b bs ih =>
    have h := ih (cancelPivot b r) (commonRowBound_cancel b r hr (hb b List.mem_cons_self))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    convert h using 1
    simp only [List.length_cons]
    ring

theorem commonRowBound_canonical_length {n E : ℕ} (r : Row n) (h : HasCommonRowBound r E) (j : Fin n) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat (r j))).length ≤ 2*E+4 := by
  obtain ⟨D, hDpos, hD, N, hN, hr⟩ := h
  rw [hr j]
  apply rational_ratio_canonical_length (N j) (D : ℤ) (Int.natCast_ne_zero.mpr hDpos.ne') E (hN j)
  simpa only [Int.natAbs_natCast] using hD

/-- The actual cancellation states visited by `insertRow`, including the
initial and terminal residue. No normalization or pivot test is approximated. -/
def insertRowTrace {n : ℕ} (bs : List (PivotRow n)) (r : Row n) : List (Row n) :=
  if hr : r = 0 then [r]
  else match bs with
    | [] => [r]
    | b :: rest => if (normalizeRow r hr).pivot < b.pivot then [r]
      else r :: insertRowTrace rest (cancelPivot b r)

theorem insertRowTrace_cons_before {n : ℕ} (b : PivotRow n) (bs : List (PivotRow n))
    (r : Row n) (hr : r ≠ 0) (hlt : (normalizeRow r hr).pivot < b.pivot) :
    insertRowTrace (b :: bs) r = [r] := by
  rw [insertRowTrace, dif_neg hr]
  exact if_pos hlt

theorem insertRowTrace_cons_after {n : ℕ} (b : PivotRow n) (bs : List (PivotRow n))
    (r : Row n) (hr : r ≠ 0) (hlt : ¬ (normalizeRow r hr).pivot < b.pivot) :
    insertRowTrace (b :: bs) r = r :: insertRowTrace bs (cancelPivot b r) := by
  rw [insertRowTrace, dif_neg hr]
  exact if_neg hlt

theorem insertRowTrace_is_cancelled_prefix {n : ℕ} (bs : List (PivotRow n)) (r v : Row n)
    (hv : v ∈ insertRowTrace bs r) :
    ∃ before after, bs = before ++ after ∧ v = cancelRows before r := by
  induction bs generalizing r with
  | nil =>
    have heq : v = r := by simpa [insertRowTrace] using hv
    exact ⟨[], [], rfl, heq⟩
  | cons b bs ih =>
    by_cases hr : r = 0
    · have heq : v = r := by simpa [insertRowTrace, hr] using hv
      exact ⟨[], b :: bs, rfl, heq⟩
    · by_cases hlt : (normalizeRow r hr).pivot < b.pivot
      · have heq : v = r := by simpa only [insertRowTrace_cons_before b bs r hr hlt, List.mem_singleton] using hv
        exact ⟨[], b :: bs, rfl, heq⟩
      · have hrec : v = r ∨ v ∈ insertRowTrace bs (cancelPivot b r) := by
          rw [insertRowTrace_cons_after b bs r hr hlt] at hv
          exact List.mem_cons.mp hv
        rcases hrec with heq | hrec
        · exact ⟨[], b :: bs, rfl, heq⟩
        · obtain ⟨before, after, heq, hv⟩ := ih _ hrec
          exact ⟨b :: before, after, by simp [heq], hv⟩

theorem rowReduce_entry_magnitudes {n : ℕ} (rows : List (Row n)) (width : ℕ)
    (hnum : ∀ r ∈ rows, ∀ j, (r j).num.natAbs ≤ 2^width)
    (hden : ∀ r ∈ rows, ∀ j, (r j).den ≤ 2^width)
    (b : PivotRow n) (hb : b ∈ rowReduce rows) (j : Fin n) :
    (b.row j).num.natAbs ≤ 2^(eliminationEntryBits rows.length n width) ∧
    (b.row j).den ≤ 2^(eliminationEntryBits rows.length n width) := by
  have h := rowReduce_entry_canonical_length rows width hnum hden b hb j
  rw [RawFractionMachine.encode_length] at h
  change (b.row j).num.natAbs.size + (b.row j).den.size + 2 ≤ _ at h
  constructor
  · exact (Nat.size_le.mp (by omega : (b.row j).num.natAbs.size ≤ eliminationEntryBits rows.length n width)).le
  · exact (Nat.size_le.mp (by omega : (b.row j).den.size ≤ eliminationEntryBits rows.length n width)).le

/-- All intermediate rows visited while inserting an original-width row into
an already reduced original matrix have polynomial canonical entry length. -/
theorem insertRowTrace_entry_canonical_length {n : ℕ} (rows : List (Row n)) (r : Row n) (width : ℕ)
    (hnum : ∀ a ∈ rows, ∀ j, (a j).num.natAbs ≤ 2^width)
    (hden : ∀ a ∈ rows, ∀ j, (a j).den ≤ 2^width)
    (hrnum : ∀ j, (r j).num.natAbs ≤ 2^width) (hrden : ∀ j, (r j).den ≤ 2^width)
    (v : Row n) (hv : v ∈ insertRowTrace (rowReduce rows) r) (j : Fin n) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat (v j))).length ≤
      2*(width*(n+1) + n*(eliminationEntryBits rows.length n width*(n+1)+1))+4 := by
  obtain ⟨before, after, hdecomp, rfl⟩ := insertRowTrace_is_cancelled_prefix (rowReduce rows) r v hv
  have hr := commonRowBound_of_entry_bounds r width hrnum hrden
  have hb : ∀ b ∈ before, HasCommonRowBound b.row (eliminationEntryBits rows.length n width*(n+1)) := by
    intro b hb
    have hmem : b ∈ rowReduce rows := by rw [hdecomp]; exact List.mem_append_left _ hb
    apply commonRowBound_of_entry_bounds
    · intro j; exact (rowReduce_entry_magnitudes rows width hnum hden b hmem j).1
    · intro j; exact (rowReduce_entry_magnitudes rows width hnum hden b hmem j).2
  have hcommon := commonRowBound_cancelRows before r hr hb
  have hlen : before.length ≤ n := by
    have h := echelon_length_le (rowReduce_echelon rows)
    rw [hdecomp, List.length_append] at h
    omega
  have hmul := Nat.mul_le_mul_right (eliminationEntryBits rows.length n width*(n+1)+1) hlen
  exact (commonRowBound_canonical_length _ hcommon j).trans (by omega)

end ImpDichotomy.LinearAlgebra

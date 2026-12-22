import Mathlib

/-!
# Executable rational row elimination

Rows use their first nonzero coordinate as pivot. All data-level operations in
this file are executable. The row-span proofs are mathematical correctness
proofs; polynomial bit complexity and a Turing-machine implementation are
separate obligations.
-/

namespace ImpDichotomy.LinearAlgebra

abbrev Row (n : ℕ) := Fin n → ℚ

def rowSpan {n : ℕ} (rows : List (Row n)) : Submodule ℚ (Row n) :=
  Submodule.span ℚ {v | v ∈ rows}

@[simp]
theorem rowSpan_nil (n : ℕ) : rowSpan ([] : List (Row n)) = ⊥ := by
  simp [rowSpan]

theorem rowSpan_cons {n : ℕ} (r : Row n) (rows : List (Row n)) :
    rowSpan (r :: rows) = (Submodule.span ℚ {r}) ⊔ rowSpan rows := by
  have hs : {v | v ∈ r :: rows} = insert r {v | v ∈ rows} := by
    ext v
    simp
  rw [rowSpan, hs, Submodule.span_insert]
  rfl

structure PivotRow (n : ℕ) where
  pivot : Fin n
  row : Row n
  pivot_one : row pivot = 1
  zero_before : ∀ j : Fin n, j < pivot → row j = 0

def rowSupport {n : ℕ} (r : Row n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => r i ≠ 0)

theorem rowSupport_nonempty {n : ℕ} (r : Row n) (hr : r ≠ 0) :
    (rowSupport r).Nonempty := by
  by_contra h
  apply hr
  funext i
  by_contra hi
  exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Normalize at the first nonzero coordinate. No choice function is used. -/
def normalizeRow {n : ℕ} (r : Row n) (hr : r ≠ 0) : PivotRow n := by
  let p := (rowSupport r).min' (rowSupport_nonempty r hr)
  have hp : r p ≠ 0 := (Finset.mem_filter.mp
    (Finset.min'_mem (rowSupport r) (rowSupport_nonempty r hr))).2
  refine ⟨p, (r p)⁻¹ • r, ?_, ?_⟩
  · change (r p)⁻¹ * r p = 1
    exact inv_mul_cancel₀ hp
  · intro j hj
    have hz : r j = 0 := by
      by_contra hne
      have hle : p ≤ j := Finset.min'_le _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      exact (not_le_of_gt hj) hle
    change (r p)⁻¹ * r j = 0
    rw [hz, mul_zero]

@[simp]
theorem normalizeRow_row {n : ℕ} (r : Row n) (hr : r ≠ 0) :
    (normalizeRow r hr).row = (r (normalizeRow r hr).pivot)⁻¹ • r := rfl

theorem normalizeRow_pivot_ne_zero {n : ℕ} (r : Row n) (hr : r ≠ 0) :
    r (normalizeRow r hr).pivot ≠ 0 :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (rowSupport r) (rowSupport_nonempty r hr))).2

theorem span_normalizeRow {n : ℕ} (r : Row n) (hr : r ≠ 0) :
    Submodule.span ℚ {(normalizeRow r hr).row} = Submodule.span ℚ {r} := by
  rw [normalizeRow_row]
  exact Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (normalizeRow_pivot_ne_zero r hr))) r

/-- Cancel a normalized pivot from a row. -/
def cancelPivot {n : ℕ} (b : PivotRow n) (r : Row n) : Row n :=
  r - r b.pivot • b.row

@[simp]
theorem cancelPivot_at_pivot {n : ℕ} (b : PivotRow n) (r : Row n) :
    cancelPivot b r b.pivot = 0 := by
  simp [cancelPivot, b.pivot_one]

theorem cancelPivot_before {n : ℕ} (b : PivotRow n) (r : Row n)
    (h : ∀ j : Fin n, j < b.pivot → r j = 0) :
    ∀ j : Fin n, j ≤ b.pivot → cancelPivot b r j = 0 := by
  intro j hj
  rcases lt_or_eq_of_le hj with hlt | rfl
  · simp [cancelPivot, h j hlt, b.zero_before j hlt]
  · exact cancelPivot_at_pivot b r

theorem row_mem_rowSpan {n : ℕ} {rows : List (Row n)} {r : Row n} (h : r ∈ rows) :
    r ∈ rowSpan rows := Submodule.subset_span h

/-- Adding a pivot row allows one to replace a row by its cancellation residue. -/
theorem span_cancelPivot_sup {n : ℕ} (b : PivotRow n) (r : Row n)
    (H : Submodule ℚ (Row n)) (hb : b.row ∈ H) :
    (Submodule.span ℚ {cancelPivot b r}) ⊔ H = (Submodule.span ℚ {r}) ⊔ H := by
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro v hv
      have heq : v = cancelPivot b r := Set.mem_singleton_iff.mp hv
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
        (Submodule.mem_sup_right (H.smul_mem _ hb))
    · exact le_sup_right
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro v hv
      have heq : v = r := Set.mem_singleton_iff.mp hv
      rw [heq]
      have hres : cancelPivot b r ∈ (Submodule.span ℚ {cancelPivot b r}) ⊔ H :=
        Submodule.mem_sup_left (Submodule.subset_span (by simp))
      have hrow : r b.pivot • b.row ∈ (Submodule.span ℚ {cancelPivot b r}) ⊔ H :=
        Submodule.mem_sup_right (H.smul_mem _ hb)
      have he : cancelPivot b r + r b.pivot • b.row = r := by
        simp [cancelPivot]
      have hs := Submodule.add_mem _ hres hrow
      rwa [he] at hs
    · exact le_sup_right

def pivotRows {n : ℕ} (bs : List (PivotRow n)) : List (Row n) := bs.map PivotRow.row

def pivotSpan {n : ℕ} (bs : List (PivotRow n)) : Submodule ℚ (Row n) :=
  rowSpan (pivotRows bs)

/-- Insert a row into a normalized echelon list. Recursion is on the finite
existing basis list, so termination is structural. -/
def insertRow {n : ℕ} (bs : List (PivotRow n)) (r : Row n) : List (PivotRow n) :=
  if hr : r = 0 then bs
  else
    match bs with
    | [] => [normalizeRow r hr]
    | b :: rest =>
      if (normalizeRow r hr).pivot < b.pivot then normalizeRow r hr :: b :: rest
      else b :: insertRow rest (cancelPivot b r)

@[simp]
theorem pivotSpan_nil (n : ℕ) : pivotSpan ([] : List (PivotRow n)) = ⊥ := by
  simp [pivotSpan, pivotRows]

theorem pivotSpan_cons {n : ℕ} (b : PivotRow n) (bs : List (PivotRow n)) :
    pivotSpan (b :: bs) = (Submodule.span ℚ {b.row}) ⊔ pivotSpan bs :=
  rowSpan_cons b.row (pivotRows bs)

theorem insertRow_span {n : ℕ} (bs : List (PivotRow n)) (r : Row n) :
    pivotSpan (insertRow bs r) = (Submodule.span ℚ {r}) ⊔ pivotSpan bs := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · subst r
      simp [insertRow]
    · have heq : insertRow ([] : List (PivotRow n)) r = [normalizeRow r hr] := by
        rw [insertRow, dif_neg hr]
      rw [heq, pivotSpan_cons, pivotSpan_nil, sup_bot_eq, span_normalizeRow]
      simp only [sup_bot_eq]
  | cons b bs ih =>
    by_cases hr : r = 0
    · subst r
      simp [insertRow]
    · by_cases hlt : (normalizeRow r hr).pivot < b.pivot
      · have heq : insertRow (b :: bs) r = normalizeRow r hr :: b :: bs := by
          rw [insertRow, dif_neg hr]
          exact if_pos hlt
        rw [heq, pivotSpan_cons, span_normalizeRow]
      · have heq : insertRow (b :: bs) r = b :: insertRow bs (cancelPivot b r) := by
          rw [insertRow, dif_neg hr]
          exact if_neg hlt
        rw [heq, pivotSpan_cons, ih, pivotSpan_cons]
        rw [sup_left_comm]
        exact span_cancelPivot_sup b r _
          (Submodule.mem_sup_left (Submodule.subset_span (by simp)))

end ImpDichotomy.LinearAlgebra

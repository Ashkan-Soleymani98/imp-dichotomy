import ImpDichotomy.Complexity.MachineRowPivot

/-! # Binary-data row insertion and its exact mathematical meaning

Pivot data consists of a binary natural index and an explicit list of
canonical fractions. The executable insertion follows the existing reducer's
zero test, pivot comparison and cancellation order. The fold form exposes its
actual loop for subsequent finite-machine compilation.
-/

namespace ImpDichotomy.Complexity.RowInsertionMachine

open Turing Computability

abbrev Coefficient := RationalCoefficient
abbrev RowData := List Coefficient
abbrev PivotData := ℕ × RowData

def pivotEncoding : FinEncoding PivotData := ProductMachine.encoding finEncodingNatBool RationalRowMachine.encoding
def basisEncoding : FinEncoding (List PivotData) := FoldMachine.listEncoding pivotEncoding

def canonicalPivot {n : ℕ} (b : LinearAlgebra.PivotRow n) : PivotData :=
  (b.pivot.val, RationalRowMachine.canonicalRow b.row)

def canonicalBasis {n : ℕ} (bs : List (LinearAlgebra.PivotRow n)) : List PivotData := bs.map canonicalPivot

def insert (bs : List PivotData) (row : RowData) : List PivotData :=
  let normalized := RowPivotMachine.normalize row
  if normalized.1 then match bs with
    | [] => [normalized.2]
    | b :: rest => if normalized.2.1 < b.1 then normalized.2 :: b :: rest
      else b :: insert rest (RationalRowMachine.cancelAt (row, b))
  else bs

theorem insert_zero {n : ℕ} (bs : List PivotData) :
    insert bs (RationalRowMachine.canonicalRow (0 : LinearAlgebra.Row n)) = bs := by
  rw [insert.eq_def, RowPivotMachine.normalize, RowPivotMachine.find_zero]
  rfl

theorem insert_cons_before (b : PivotData) (bs : List PivotData) (row : RowData)
    (hflag : (RowPivotMachine.normalize row).1 = true)
    (hlt : (RowPivotMachine.normalize row).2.1 < b.1) :
    insert (b :: bs) row = (RowPivotMachine.normalize row).2 :: b :: bs := by
  rw [insert.eq_def]
  dsimp only
  rw [hflag]
  exact if_pos hlt

theorem insert_cons_after (b : PivotData) (bs : List PivotData) (row : RowData)
    (hflag : (RowPivotMachine.normalize row).1 = true)
    (hlt : ¬ (RowPivotMachine.normalize row).2.1 < b.1) :
    insert (b :: bs) row = b :: insert bs (RationalRowMachine.cancelAt (row, b)) := by
  rw [insert.eq_def]
  dsimp only
  rw [hflag]
  exact if_neg hlt

/-- No surrogate elimination algorithm: erasure of canonical records agrees
with the existing `insertRow`, for every mathematical pivot list. -/
theorem insert_canonical {n : ℕ} (bs : List (LinearAlgebra.PivotRow n)) (r : LinearAlgebra.Row n) :
    insert (canonicalBasis bs) (RationalRowMachine.canonicalRow r) =
      canonicalBasis (LinearAlgebra.insertRow bs r) := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · subst r
      rw [insert_zero, LinearAlgebra.insertRow_zero]
    · rw [insert.eq_def, RowPivotMachine.normalize_canonicalRow r hr, LinearAlgebra.insertRow_nil r hr]
      rfl
  | cons b bs ih =>
    by_cases hr : r = 0
    · subst r
      rw [insert_zero, LinearAlgebra.insertRow_zero]
    · have hnorm := RowPivotMachine.normalize_canonicalRow r hr
      have hflag : (RowPivotMachine.normalize (RationalRowMachine.canonicalRow r)).1 = true := congrArg Prod.fst hnorm
      by_cases hlt : (LinearAlgebra.normalizeRow r hr).pivot < b.pivot
      · have hlt' : (RowPivotMachine.normalize (RationalRowMachine.canonicalRow r)).2.1 < (canonicalPivot b).1 := by
          rw [hnorm]
          exact hlt
        rw [canonicalBasis, List.map_cons, insert_cons_before _ _ _ hflag hlt', hnorm,
          LinearAlgebra.insertRow_cons_before _ _ _ hr hlt]
        rfl
      · have hlt' : ¬ (RowPivotMachine.normalize (RationalRowMachine.canonicalRow r)).2.1 < (canonicalPivot b).1 := by
          rw [hnorm]
          exact hlt
        rw [canonicalBasis, List.map_cons, insert_cons_after _ _ _ hflag hlt',
          LinearAlgebra.insertRow_cons_after _ _ _ hr hlt]
        change canonicalPivot b :: insert (canonicalBasis bs) (RationalRowMachine.cancelAt
          (RationalRowMachine.canonicalRow r, (b.pivot.val, RationalRowMachine.canonicalRow b.row))) = _
        rw [RationalRowMachine.cancelAt_canonicalRow, ih]
        rfl

abbrev State := RowData × (Bool × List PivotData)

def stateEncoding : FinEncoding State :=
  ProductMachine.encoding RationalRowMachine.encoding (ProductMachine.encoding finEncodingBoolBool basisEncoding)

def step (pair : PivotData × State) : State :=
  let b := pair.1
  let row := pair.2.1
  let done := pair.2.2.1
  let out := pair.2.2.2
  if done then (row, (true, out ++ [b])) else
    let normalized := RowPivotMachine.normalize row
    if normalized.1 then
      if normalized.2.1 < b.1 then (row, (true, out ++ [normalized.2, b]))
      else (RationalRowMachine.cancelAt (row, b), (false, out ++ [b]))
    else (row, (true, out ++ [b]))

def finish (state : State) : List PivotData :=
  if state.2.1 then state.2.2 else state.2.2 ++ insert [] state.1

theorem finish_fold_step (bs : List PivotData) (state : State) :
    finish (FoldMachine.fold step bs state) =
      state.2.2 ++ (if state.2.1 then bs else insert bs state.1) := by
  induction bs generalizing state with
  | nil =>
    rcases state with ⟨row, done, out⟩
    cases done <;> simp [FoldMachine.fold_nil, finish]
  | cons b bs ih =>
    rw [FoldMachine.fold_cons, ih]
    rcases state with ⟨row, done, out⟩
    cases hd : done with
    | true => simp [step, List.append_assoc]
    | false =>
      by_cases hn : (RowPivotMachine.normalize row).1
      · by_cases hlt : (RowPivotMachine.normalize row).2.1 < b.1
        · rw [insert_cons_before b bs row hn hlt]
          simp [step, hn, hlt, List.append_assoc]
        · rw [insert_cons_after b bs row hn hlt]
          simp [step, hn, hlt, List.append_assoc]
      · have hi : insert (b :: bs) row = b :: bs := by rw [insert.eq_def]; simp only [hn, Bool.false_eq_true, ↓reduceIte]
        rw [hi]
        simp [step, hn, List.append_assoc]

theorem insert_eq_fold (bs : List PivotData) (row : RowData) :
    insert bs row = finish (FoldMachine.fold step bs (row, (false, []))) := by
  rw [finish_fold_step]
  rfl

end ImpDichotomy.Complexity.RowInsertionMachine

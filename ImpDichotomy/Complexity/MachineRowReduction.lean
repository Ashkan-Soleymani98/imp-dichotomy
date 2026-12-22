import ImpDichotomy.Complexity.MachineRowReductionBounds

/-! # An actual polynomial-time Gaussian row reducer and rank machine

The source is an explicit delimited list of signed binary fraction rows.
Every loop and arithmetic operation has a checked finite TM2 execution bound.
On uniform canonical matrix inputs the output agrees exactly with the existing
`LinearAlgebra.rowReduce`; total ragged inputs use width-change restart semantics.
-/

namespace ImpDichotomy.Complexity.RowReductionMachine

open Turing Computability MachineComposition
open LinearAlgebra

def encoding : FinEncoding (List RowData) := FoldMachine.listEncoding rowEncoding

def reduce (rows : List RowData) : List RowInsertionMachine.PivotData :=
  (FoldMachine.fold step rows.reverse ([],[])).2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding RowInsertionMachine.basisEncoding reduce := by
  have hr := EncodedListReverseMachine.computableInPolyTime rowEncoding
  have hf := foldFromInitialComputableInPolyTime rowEncoding stateEncoding step ([],[]) stepComputableInPolyTime
    prefixPolynomial prefixSizeBound
  have h := MachineComposition.comp (MachineComposition.comp hr hf)
    (productSecondTotalComputableInPolyTime columnsEncoding RowInsertionMachine.basisEncoding)
  simpa only [Function.comp_def, reduce, encoding, stateEncoding] using h

def mathematicalStep {n : ℕ} (pair : Row n × List (PivotRow n)) : List (PivotRow n) := insertRow pair.2 pair.1

theorem fold_canonical {n : ℕ} (rows : List (Row n)) (bs : List (PivotRow n)) :
    FoldMachine.fold step (rows.map RationalRowMachine.canonicalRow)
      (List.replicate n (), RowInsertionMachine.canonicalBasis bs) =
      (List.replicate n (), RowInsertionMachine.canonicalBasis (FoldMachine.fold mathematicalStep rows bs)) := by
  induction rows generalizing bs with
  | nil => rfl
  | cons r rows ih =>
    rw [List.map_cons, FoldMachine.fold_cons, step_canonical, ih, FoldMachine.fold_cons]
    rfl

theorem step_initial_canonical {n : ℕ} (r : Row n) :
    step (RationalRowMachine.canonicalRow r, ([],[])) =
      (List.replicate n (), RowInsertionMachine.canonicalBasis (insertRow [] r)) := by
  rw [step, canonicalize_canonicalRow, columns_eq_replicate]
  simp only [RationalRowMachine.canonicalRow, List.length_ofFn, List.length_nil, ite_self]
  exact congrArg (fun basis => (List.replicate n (),basis)) (RowInsertionMachine.insert_canonical [] r)

theorem fold_initial_canonical_basis {n : ℕ} (rows : List (Row n)) :
    (FoldMachine.fold step (rows.map RationalRowMachine.canonicalRow) ([],[])).2 =
      RowInsertionMachine.canonicalBasis (FoldMachine.fold mathematicalStep rows []) := by
  cases rows with
  | nil => rfl
  | cons r rows =>
    rw [List.map_cons, FoldMachine.fold_cons, step_initial_canonical, fold_canonical, FoldMachine.fold_cons]
    rfl

theorem mathematical_fold_eq_rowReduce_reverse {n : ℕ} (rows : List (Row n)) :
    FoldMachine.fold mathematicalStep rows [] = rowReduce rows.reverse := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton rows r ih =>
    rw [FoldMachine.fold_append, FoldMachine.fold_cons, FoldMachine.fold_nil,
      List.reverse_append, List.reverse_singleton, List.singleton_append, rowReduce]
    exact congrArg (fun bs => insertRow bs r) ih

/-- Exact mathematical data agreement with the existing Gaussian reducer. -/
theorem reduce_canonical {n : ℕ} (rows : List (Row n)) :
    reduce (rows.map RationalRowMachine.canonicalRow) = RowInsertionMachine.canonicalBasis (rowReduce rows) := by
  unfold reduce
  rw [← List.map_reverse, fold_initial_canonical_basis, mathematical_fold_eq_rowReduce_reverse, List.reverse_reverse]

def rank (rows : List RowData) : ℕ := (reduce rows).length

noncomputable def rankComputableInPolyTime : TM2ComputableInPolyTime encoding finEncodingNatBool rank :=
  MachineComposition.comp computableInPolyTime (ListLengthMachine.computableInPolyTime RowInsertionMachine.pivotEncoding)

@[simp] theorem rank_canonical {n : ℕ} (rows : List (Row n)) :
    rank (rows.map RationalRowMachine.canonicalRow) = rankRows rows := by
  rw [rank, reduce_canonical]
  exact List.length_map _

end ImpDichotomy.Complexity.RowReductionMachine

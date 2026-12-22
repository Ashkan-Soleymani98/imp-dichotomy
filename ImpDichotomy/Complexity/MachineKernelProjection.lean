import ImpDichotomy.Complexity.MachineKernelProjectionBounds

/-! # An actual polynomial-time rational kernel-projection machine -/

namespace ImpDichotomy.Complexity.KernelProjectionMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev RowData := ClearEquationMachine.RowData

def encoding : FinEncoding (List RowInsertionMachine.PivotData × RowData) :=
  ProductMachine.encoding RowInsertionMachine.basisEncoding RationalRowMachine.encoding

def project (pair : List RowInsertionMachine.PivotData × RowData) : RowData :=
  FoldMachine.fold (fun arg => ClearEquationMachine.clear arg) pair.1.reverse pair.2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding RationalRowMachine.encoding project := by
  have hb := MachineComposition.comp
    (productFirstTotalComputableInPolyTime RowInsertionMachine.basisEncoding RationalRowMachine.encoding)
    (EncodedListReverseMachine.computableInPolyTime RowInsertionMachine.pivotEncoding)
  have hv := productSecondTotalComputableInPolyTime RowInsertionMachine.basisEncoding RationalRowMachine.encoding
  have hi := fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hv
  have hf := foldComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding
    (fun pair => ClearEquationMachine.clear pair) ClearEquationMachine.computableInPolyTime prefixPolynomial prefixSizeBound
  simpa only [Function.comp_def, project, encoding] using MachineComposition.comp hi hf

def mathematicalStep {n : ℕ} (pair : PivotRow n × Row n) : Row n := clearEquation pair.1 pair.2

theorem fold_canonical {n : ℕ} (bs : List (PivotRow n)) (v : Row n) :
    FoldMachine.fold (fun arg => ClearEquationMachine.clear arg) (bs.map RowInsertionMachine.canonicalPivot)
      (RationalRowMachine.canonicalRow v) =
      RationalRowMachine.canonicalRow (FoldMachine.fold mathematicalStep bs v) := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, FoldMachine.fold_cons, ClearEquationMachine.clear_canonical, ih, FoldMachine.fold_cons]
    rfl

theorem mathematical_fold_reverse {n : ℕ} (bs : List (PivotRow n)) (v : Row n) :
    FoldMachine.fold mathematicalStep bs.reverse v = kernelProjection bs v := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, FoldMachine.fold_append, FoldMachine.fold_cons, FoldMachine.fold_nil, ih]
    rfl

theorem project_canonical {n : ℕ} (bs : List (PivotRow n)) (v : Row n) :
    project (RowInsertionMachine.canonicalBasis bs, RationalRowMachine.canonicalRow v) =
      RationalRowMachine.canonicalRow (kernelProjection bs v) := by
  unfold project RowInsertionMachine.canonicalBasis
  rw [← List.map_reverse, fold_canonical, mathematical_fold_reverse]

end ImpDichotomy.Complexity.KernelProjectionMachine

import ImpDichotomy.Complexity.MachineUnitVectors

/-! # Actual polynomial-time rational kernel spanning rows and basis

An explicit unit-declaration list supplies the dimension even when the input
matrix has no rows. The checked unit-vector enumerator, Gaussian reducer,
backward-substitution program and context mapper construct the exact existing
kernel spanning list. A final Gaussian reduction gives the exact existing
kernel basis. Every runtime certificate is unconditional on encoded raw data.
-/

namespace ImpDichotomy.Complexity.KernelBasisMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev RowData := List RationalCoefficient

def encoding : FinEncoding (List Unit × List RowData) :=
  ProductMachine.encoding UnitVectorMachine.columnsEncoding RowReductionMachine.encoding

def spanning (pair : List Unit × List RowData) : List RowData :=
  (UnitVectorMachine.units pair.1).map (fun v => KernelProjectionMachine.project (RowReductionMachine.reduce pair.2,v))

noncomputable def spanningComputableInPolyTime :
    TM2ComputableInPolyTime encoding RowReductionMachine.encoding spanning := by
  have hc := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding RowReductionMachine.encoding
  have hm := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding RowReductionMachine.encoding
  have hb := MachineComposition.comp hm RowReductionMachine.computableInPolyTime
  have hu := MachineComposition.comp hc UnitVectorMachine.unitsComputableInPolyTime
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hu hb
  have hproject := MachineComposition.comp
    (productSwapComputableInPolyTime RationalRowMachine.encoding RowInsertionMachine.basisEncoding)
    KernelProjectionMachine.computableInPolyTime
  have hmap := encodedListMapWithContextComputableInPolyTime RationalRowMachine.encoding RationalRowMachine.encoding
    RowInsertionMachine.basisEncoding (fun pair : RowData × List RowInsertionMachine.PivotData =>
      KernelProjectionMachine.project (pair.2,pair.1)) hproject
  simpa only [Function.comp_def, spanning, encoding] using MachineComposition.comp harg hmap

def basis (pair : List Unit × List RowData) : List RowInsertionMachine.PivotData :=
  RowReductionMachine.reduce (spanning pair)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding RowInsertionMachine.basisEncoding basis :=
  MachineComposition.comp spanningComputableInPolyTime RowReductionMachine.computableInPolyTime

def nullity (pair : List Unit × List RowData) : ℕ := (basis pair).length

noncomputable def nullityComputableInPolyTime : TM2ComputableInPolyTime encoding finEncodingNatBool nullity :=
  MachineComposition.comp computableInPolyTime (ListLengthMachine.computableInPolyTime RowInsertionMachine.pivotEncoding)

theorem spanning_canonical {n : ℕ} (rows : List (Row n)) :
    spanning (List.replicate n (), rows.map RationalRowMachine.canonicalRow) =
      (kernelRows rows).map RationalRowMachine.canonicalRow := by
  unfold spanning kernelRows
  rw [RowReductionMachine.reduce_canonical, UnitVectorMachine.units_canonical]
  simp only [List.map_map, Function.comp_def, KernelProjectionMachine.project_canonical]

theorem basis_canonical {n : ℕ} (rows : List (Row n)) :
    basis (List.replicate n (), rows.map RationalRowMachine.canonicalRow) =
      RowInsertionMachine.canonicalBasis (kernelBasis rows) := by
  rw [basis, spanning_canonical, RowReductionMachine.reduce_canonical]
  rfl

theorem nullity_canonical {n : ℕ} (rows : List (Row n)) :
    nullity (List.replicate n (), rows.map RationalRowMachine.canonicalRow) = n-rankRows rows := by
  rw [nullity, basis_canonical]
  change ((kernelBasis rows).map RowInsertionMachine.canonicalPivot).length = _
  rw [List.length_map, kernelBasis_length]

theorem basis_spans_commonKernel {n : ℕ} (rows : List (Row n)) :
    ∃ bs : List (PivotRow n), basis (List.replicate n (),rows.map RationalRowMachine.canonicalRow) =
      RowInsertionMachine.canonicalBasis bs ∧ pivotSpan bs = commonKernel rows := by
  exact ⟨kernelBasis rows, basis_canonical rows, kernelBasis_span rows⟩

end ImpDichotomy.Complexity.KernelBasisMachine

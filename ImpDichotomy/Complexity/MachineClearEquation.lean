import ImpDichotomy.Complexity.MachineListUpdate
import ImpDichotomy.LinearAlgebra.KernelBasis

/-! # Actual normalized backward-substitution step

A checked dot product computes the equation residual; binary lookup and
normalized subtraction compute the replacement pivot value; an actual indexed
list scan writes exactly that coordinate. Numeric pivots and fractions stay
on stacks throughout.
-/

namespace ImpDichotomy.Complexity.ClearEquationMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev RowData := List RationalCoefficient

def encoding : FinEncoding (RowInsertionMachine.PivotData × RowData) :=
  ProductMachine.encoding RowInsertionMachine.pivotEncoding RationalRowMachine.encoding

def clear (pair : RowInsertionMachine.PivotData × RowData) : RowData :=
  ListUpdateMachine.update (pair.2, (pair.1.1, NormalizedFractionMachine.sub
    (IndexedPolynomialMachine.lookupValue (pair.1.1,pair.2), MatrixVectorMachine.dot (pair.1.2,pair.2))))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime encoding RationalRowMachine.encoding clear := by
  have hb := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding
  have hv := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding
  have hp := MachineComposition.comp hb (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hr := MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hcurrent := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hv)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  have hdot := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hv)
    MatrixVectorMachine.dotComputableInPolyTime
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcurrent hdot)
    NormalizedFractionMachine.subComputableInPolyTime
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hnew)
  simpa only [Function.comp_def, clear, encoding] using MachineComposition.comp harg
    (ListUpdateMachine.computableInPolyTime RawFractionMachine.encoding)

@[simp] theorem clear_length (b : RowInsertionMachine.PivotData) (v : RowData) :
    (clear (b,v)).length = v.length := ListUpdateMachine.update_length _ _ _

theorem clear_canonical {n : ℕ} (b : PivotRow n) (v : Row n) :
    clear (RowInsertionMachine.canonicalPivot b, RationalRowMachine.canonicalRow v) =
      RationalRowMachine.canonicalRow (clearEquation b v) := by
  unfold clear RowInsertionMachine.canonicalPivot
  dsimp only
  rw [RationalRowMachine.lookup_canonicalRow, MatrixVectorMachine.dot_canonical, NormalizedFractionMachine.sub_eq_ofRat]
  simp only [RationalCoefficient.value_ofRat]
  unfold RationalRowMachine.canonicalRow
  rw [ListUpdateMachine.update_ofFn_fin]
  apply congrArg List.ofFn
  funext i
  by_cases hi : i = b.pivot
  · subst i
    simp [clearEquation_apply]
  · simp [clearEquation_apply, hi]

end ImpDichotomy.Complexity.ClearEquationMachine

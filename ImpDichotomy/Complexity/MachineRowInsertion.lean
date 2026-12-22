import ImpDichotomy.Complexity.MachineRowInsertionBounds

/-! # The actual polynomial-time binary row-insertion machine

The body, finalization and uniform raw-data accumulator bound are all proved.
The resulting certificate accepts arbitrary encoded basis/row lists; canonical
mathematical pivots agree exactly with the existing `insertRow`.
-/

namespace ImpDichotomy.Complexity.RowInsertionMachine

open Turing Computability MachineComposition

def encoding : FinEncoding (List PivotData × RowData) := ProductMachine.encoding basisEncoding RationalRowMachine.encoding

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding basisEncoding (fun pair => insert pair.1 pair.2) := by
  have hb := productFirstTotalComputableInPolyTime basisEncoding RationalRowMachine.encoding
  have hr := productSecondTotalComputableInPolyTime basisEncoding RationalRowMachine.encoding
  have hfalse := constantEncodedComputableInPolyTime encoding finEncodingBoolBool false
  have hempty := constantEncodedComputableInPolyTime encoding basisEncoding []
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfalse hempty)
  have hi := fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hs
  have hf := foldComputableInPolyTime pivotEncoding stateEncoding step stepComputableInPolyTime prefixPolynomial prefixSizeBound
  have h := MachineComposition.comp (MachineComposition.comp hi hf) finishComputableInPolyTime
  simpa only [Function.comp_def, ← insert_eq_fold, encoding, stateEncoding] using h

end ImpDichotomy.Complexity.RowInsertionMachine

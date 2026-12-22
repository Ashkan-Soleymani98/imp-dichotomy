import ImpDichotomy.Complexity.BinaryRowInsertion

/-! # Actual finite-machine row-insertion body and finalization

All tests, list updates, normalized pivot construction and cancellation calls
are composed from checked finite TM2 programs. The full insertion loop's
uniform accumulator-size proof is a separate obligation.
-/

namespace ImpDichotomy.Complexity.RowInsertionMachine

open Turing Computability MachineComposition

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding pivotEncoding stateEncoding) stateEncoding step := by
  let eb := ProductMachine.encoding finEncodingBoolBool basisEncoding
  let ein := ProductMachine.encoding pivotEncoding stateEncoding
  have hb := productFirstTotalComputableInPolyTime pivotEncoding stateEncoding
  have hs := productSecondTotalComputableInPolyTime pivotEncoding stateEncoding
  have hr := MachineComposition.comp hs (productFirstTotalComputableInPolyTime RationalRowMachine.encoding eb)
  have htail := MachineComposition.comp hs (productSecondTotalComputableInPolyTime RationalRowMachine.encoding eb)
  have hdone := MachineComposition.comp htail (productFirstTotalComputableInPolyTime finEncodingBoolBool basisEncoding)
  have hout := MachineComposition.comp htail (productSecondTotalComputableInPolyTime finEncodingBoolBool basisEncoding)
  have hnorm := MachineComposition.comp hr RowPivotMachine.normalizeComputableInPolyTime
  have hflag := MachineComposition.comp hnorm (productFirstTotalComputableInPolyTime finEncodingBoolBool pivotEncoding)
  have hnew := MachineComposition.comp hnorm (productSecondTotalComputableInPolyTime finEncodingBoolBool pivotEncoding)
  have hnewIndex := MachineComposition.comp hnew (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have holdIndex := MachineComposition.comp hb (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hlt := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnewIndex holdIndex)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime)
  have htrue := constantEncodedComputableInPolyTime ein finEncodingBoolBool true
  have hfalse := constantEncodedComputableInPolyTime ein finEncodingBoolBool false
  have holdSingleton := MachineComposition.comp hb (FoldMachine.singletonComputableInPolyTime pivotEncoding)
  have hnewSingleton := MachineComposition.comp hnew (FoldMachine.singletonComputableInPolyTime pivotEncoding)
  have houtOld := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hout holdSingleton)
    (FoldMachine.appendComputableInPolyTime pivotEncoding)
  have houtNew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hout hnewSingleton)
    (FoldMachine.appendComputableInPolyTime pivotEncoding)
  have houtNewOld := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator houtNew holdSingleton)
    (FoldMachine.appendComputableInPolyTime pivotEncoding)
  have hkeep := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htrue houtOld)
  have hinsert := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htrue houtNewOld)
  have hcancelRow := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hb)
    RationalRowMachine.cancelAtComputableInPolyTime
  have hcancel := fanoutComputableInPolyTime ProductMachine.Symbol.separator hcancelRow
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfalse houtOld)
  have hnonzero := ConditionalMachine.branchComputableInPolyTime ein stateEncoding .separator hlt hinsert hcancel
  have hactive := ConditionalMachine.branchComputableInPolyTime ein stateEncoding .separator hflag hnonzero hkeep
  have h := ConditionalMachine.branchComputableInPolyTime ein stateEncoding .separator hdone hkeep hactive
  simpa only [Function.comp_def, step, ein, eb, stateEncoding, RowPivotMachine.normalizedEncoding,
    decide_eq_true_eq, List.append_assoc, List.singleton_append] using h

noncomputable def finishComputableInPolyTime :
    TM2ComputableInPolyTime stateEncoding basisEncoding finish := by
  let eb := ProductMachine.encoding finEncodingBoolBool basisEncoding
  have hr := productFirstTotalComputableInPolyTime RationalRowMachine.encoding eb
  have htail := productSecondTotalComputableInPolyTime RationalRowMachine.encoding eb
  have hdone := MachineComposition.comp htail (productFirstTotalComputableInPolyTime finEncodingBoolBool basisEncoding)
  have hout := MachineComposition.comp htail (productSecondTotalComputableInPolyTime finEncodingBoolBool basisEncoding)
  have hnorm := MachineComposition.comp hr RowPivotMachine.normalizeComputableInPolyTime
  have hflag := MachineComposition.comp hnorm (productFirstTotalComputableInPolyTime finEncodingBoolBool pivotEncoding)
  have hnew := MachineComposition.comp hnorm (productSecondTotalComputableInPolyTime finEncodingBoolBool pivotEncoding)
  have hsingleton := MachineComposition.comp hnew (FoldMachine.singletonComputableInPolyTime pivotEncoding)
  have hempty := constantEncodedComputableInPolyTime stateEncoding basisEncoding []
  have hlast := ConditionalMachine.branchComputableInPolyTime stateEncoding basisEncoding .separator hflag hsingleton hempty
  have happend := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hout hlast)
    (FoldMachine.appendComputableInPolyTime pivotEncoding)
  have h := ConditionalMachine.branchComputableInPolyTime stateEncoding basisEncoding .separator hdone hout happend
  have hi (row : RowData) : insert [] row = if (RowPivotMachine.normalize row).1 then [(RowPivotMachine.normalize row).2] else [] := by
    rw [insert.eq_def]
  simpa only [Function.comp_def, finish, hi, eb, stateEncoding, RowPivotMachine.normalizedEncoding] using h

end ImpDichotomy.Complexity.RowInsertionMachine

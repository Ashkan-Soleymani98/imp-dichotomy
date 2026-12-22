import ImpDichotomy.Complexity.MachineRowReduction

/-! # Actual polynomial-time rational row-span membership test

Two checked Gaussian rank computations, explicit list prepending, and binary
natural equality decide membership. Exact agreement with the existing
mathematical row-span predicate holds on uniform canonical matrix/query rows.
-/

namespace ImpDichotomy.Complexity.RowSpanMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev RowData := RowReductionMachine.RowData

def encoding : FinEncoding (List RowData × RowData) :=
  ProductMachine.encoding RowReductionMachine.encoding RowReductionMachine.rowEncoding

def check (pair : List RowData × RowData) : Bool :=
  decide (RowReductionMachine.rank (pair.2 :: pair.1) = RowReductionMachine.rank pair.1)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding finEncodingBoolBool check := by
  have hm := productFirstTotalComputableInPolyTime RowReductionMachine.encoding RowReductionMachine.rowEncoding
  have hr := productSecondTotalComputableInPolyTime RowReductionMachine.encoding RowReductionMachine.rowEncoding
  have hs := MachineComposition.comp hr (FoldMachine.singletonComputableInPolyTime RowReductionMachine.rowEncoding)
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hm)
    (FoldMachine.appendComputableInPolyTime RowReductionMachine.rowEncoding)
  have hleft := MachineComposition.comp hp RowReductionMachine.rankComputableInPolyTime
  have hright := MachineComposition.comp hm RowReductionMachine.rankComputableInPolyTime
  simpa only [Function.comp_def, check, encoding, List.singleton_append] using
    MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hleft hright)
      natEqualityComputableInPolyTime

theorem check_canonical {n : ℕ} (rows : List (Row n)) (r : Row n) :
    check (rows.map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow r) = rowSpanCheck rows r := by
  unfold check rowSpanCheck
  dsimp only
  rw [← List.map_cons, RowReductionMachine.rank_canonical, RowReductionMachine.rank_canonical]

theorem check_canonical_eq_true_iff {n : ℕ} (rows : List (Row n)) (r : Row n) :
    check (rows.map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow r) = true ↔ r ∈ rowSpan rows := by
  rw [check_canonical, rowSpanCheck_eq_true_iff]

end ImpDichotomy.Complexity.RowSpanMachine

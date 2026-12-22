import ImpDichotomy.Complexity.MachineListMapIndexedContext
import ImpDichotomy.Complexity.MachineListFlatten
import ImpDichotomy.Complexity.MachineConditional

/-! # Actual binary-index prefix selection

The binary bound is compared to the actual position during an indexed
scan. The program never allocates a unary copy of an arbitrary bound.
-/

namespace ImpDichotomy.Complexity.ListTakeMachine

open Turing Computability MachineComposition

variable {A : Type}

def select (pair : A × (ℕ × ℕ)) : List A :=
  if pair.2.1 < pair.2.2 then [pair.1] else []

theorem flatten_mapFrom (xs : List A) (start bound : ℕ) :
    (IndexedContextMapMachine.mapFrom select bound start xs).flatten = xs.take (bound - start) := by
  induction xs generalizing start with
  | nil => simp [IndexedContextMapMachine.mapFrom]
  | cons a xs ih =>
    by_cases h : start < bound
    · have hs : bound - start = (bound - (start+1)) + 1 := by omega
      simp only [IndexedContextMapMachine.mapFrom, select, if_pos h, List.flatten_cons,
        List.singleton_append, ih, hs, List.take_succ_cons]
    · have hs : bound - start = 0 := by omega
      have ht : bound - (start+1) = 0 := by omega
      simp only [IndexedContextMapMachine.mapFrom, select, if_neg h, List.flatten_cons,
        List.nil_append, ih, hs, ht, List.take_zero]

noncomputable def selectComputableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool finEncodingNatBool))
      (FoldMachine.listEncoding ea) select := by
  let en := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  let ein := ProductMachine.encoding ea en
  have ha := productFirstTotalComputableInPolyTime ea en
  have hn := productSecondTotalComputableInPolyTime ea en
  have hlt := MachineComposition.comp (MachineComposition.comp hn RawFractionMachine.natPairAdapter)
    natLessThanComputableInPolyTime
  have hs := MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime ea)
  have hz := constantEncodedComputableInPolyTime ein (FoldMachine.listEncoding ea) []
  simpa only [Function.comp_def, id_eq, decide_eq_true_eq, select] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hlt hs hz

noncomputable def computableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (FoldMachine.listEncoding ea) finEncodingNatBool)
      (FoldMachine.listEncoding ea) (fun pair : List A × ℕ => pair.1.take pair.2) := by
  have hm := IndexedContextMapMachine.computableInPolyTime ea (FoldMachine.listEncoding ea)
    finEncodingNatBool select (selectComputableInPolyTime ea)
  have h := MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime ea)
  simpa only [Function.comp_def, flatten_mapFrom, Nat.sub_zero] using h

end ImpDichotomy.Complexity.ListTakeMachine

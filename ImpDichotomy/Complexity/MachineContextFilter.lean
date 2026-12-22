import ImpDichotomy.Complexity.MachineListFlatten
import ImpDichotomy.Complexity.MachineListMapContext
import ImpDichotomy.Complexity.MachineConditional

/-! # Actual predicate filtering with a stack-held context -/

namespace ImpDichotomy.Complexity.ContextFilterMachine

open Turing Computability MachineComposition

variable {A C : Type}

def selected (test : A × C → Bool) (pair : A × C) : List A := if test pair then [pair.1] else []

noncomputable def selectedComputableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (test : A × C → Bool) (htest : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) finEncodingBoolBool test) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea ec) (FoldMachine.listEncoding ea) (selected test) := by
  have hy := MachineComposition.comp (productFirstTotalComputableInPolyTime ea ec)
    (FoldMachine.singletonComputableInPolyTime ea)
  have hn := constantEncodedComputableInPolyTime (ProductMachine.encoding ea ec) (FoldMachine.listEncoding ea) []
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator htest hy hn

theorem flatMap_selected (test : A × C → Bool) (xs : List A) (ctx : C) :
    (xs.map (fun a => selected test (a,ctx))).flatten = xs.filter (fun a => test (a,ctx)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.flatten_cons,ih]
    cases h:test (a,ctx) <;> simp [selected,h]

noncomputable def computableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (test : A × C → Bool) (htest : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) finEncodingBoolBool test) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ec) (FoldMachine.listEncoding ea)
      (fun pair : List A × C => pair.1.filter (fun a => test (a,pair.2))) := by
  have hm := encodedListMapWithContextComputableInPolyTime ea (FoldMachine.listEncoding ea) ec
    (selected test) (selectedComputableInPolyTime ea ec test htest)
  simpa only [Function.comp_def,flatMap_selected] using MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime ea)

end ImpDichotomy.Complexity.ContextFilterMachine

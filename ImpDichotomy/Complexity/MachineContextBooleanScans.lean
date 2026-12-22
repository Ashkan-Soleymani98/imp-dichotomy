import ImpDichotomy.Complexity.MachineBooleanLists
import ImpDichotomy.Complexity.MachineListMapContext

/-! # Actual all/any predicate scans with variable context -/

namespace ImpDichotomy.Complexity.ContextBooleanScanMachine

open Turing Computability MachineComposition

noncomputable def orComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool)
      finEncodingBoolBool (fun pair : Bool × Bool => pair.1 || pair.2) := by
  have hl := MachineComposition.comp
    (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingBoolBool) booleanNotComputableInPolyTime
  have hr := MachineComposition.comp
    (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingBoolBool) booleanNotComputableInPolyTime
  have h := MachineComposition.comp (MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr) BooleanListMachine.andComputableInPolyTime)
    booleanNotComputableInPolyTime
  simpa only [Function.comp_def,Bool.not_and,Bool.not_not,id_eq] using h

noncomputable def allComputableInPolyTime {A C : Type} (ea : FinEncoding A) (ec : FinEncoding C)
    (test : A × C → Bool) (htest : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) finEncodingBoolBool test) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ec) finEncodingBoolBool
      (fun pair : List A × C => pair.1.all (fun a => test (a,pair.2))) := by
  have hm := encodedListMapWithContextComputableInPolyTime ea finEncodingBoolBool ec test htest
  simpa only [Function.comp_def,List.all_map,id_eq] using MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

theorem not_all_not_eq_any {A : Type} (f : A → Bool) (xs : List A) :
    (!(xs.all (fun a => !f a))) = xs.any f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [List.all_cons,List.any_cons,Bool.not_and,Bool.not_not] using congrArg (fun b => f a || b) ih

noncomputable def anyComputableInPolyTime {A C : Type} (ea : FinEncoding A) (ec : FinEncoding C)
    (test : A × C → Bool) (htest : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) finEncodingBoolBool test) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ec) finEncodingBoolBool
      (fun pair : List A × C => pair.1.any (fun a => test (a,pair.2))) := by
  have hnot := MachineComposition.comp htest booleanNotComputableInPolyTime
  have hall := allComputableInPolyTime ea ec (fun pair => !test pair) hnot
  simpa only [Function.comp_def,not_all_not_eq_any,id_eq] using MachineComposition.comp hall booleanNotComputableInPolyTime

end ImpDichotomy.Complexity.ContextBooleanScanMachine

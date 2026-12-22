import ImpDichotomy.Complexity.MachineNatListEquality
import ImpDichotomy.Complexity.MachineFiniteData

/-! # Actual equality of words over any fixed finite domain -/

namespace ImpDichotomy.Complexity.FiniteListEqualityMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def digit (a : D) : ℕ := ((Fintype.equivFin D) a).val

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (FoldMachine.listEncoding (singletonEncoding D)) (FoldMachine.listEncoding (singletonEncoding D)))
      finEncodingBoolBool (fun pair : List D × List D => decide (pair.1=pair.2)) := by
  let ed := FoldMachine.listEncoding (singletonEncoding D)
  have hm := encodedListMapComputableInPolyTime (singletonEncoding D) finEncodingNatBool digit
    (finiteInputFunctionComputableInPolyTime finEncodingNatBool false digit)
  have hl := MachineComposition.comp (productFirstTotalComputableInPolyTime ed ed) hm
  have hr := MachineComposition.comp (productSecondTotalComputableInPolyTime ed ed) hm
  have h := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr)
    NatListEqualityMachine.computableInPolyTime
  have hinj : Function.Injective (digit (D := D)) := fun _ _ h =>
    (Fintype.equivFin D).injective (Fin.ext h)
  have he : (fun pair : List D × List D => decide (pair.1.map digit=pair.2.map digit))=
      (fun pair : List D × List D => decide (pair.1=pair.2)) := by
    funext pair
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact List.map_inj_right hinj
  simpa only [Function.comp_def,he,ed] using h

end ImpDichotomy.Complexity.FiniteListEqualityMachine

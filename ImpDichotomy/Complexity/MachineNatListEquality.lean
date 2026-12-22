import ImpDichotomy.Complexity.MachineListMapIndexedContext
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Complexity.MachineOptionValue
import ImpDichotomy.Complexity.MachineRationalRows
import ImpDichotomy.Complexity.MachineBooleanLists

/-! # Actual equality of two binary-natural lists

Indexed comparison is guarded by equality of the actual list lengths. Each
lookup consumes list items, including when the supplied numeric index is large.
The fixed zero fallback therefore cannot equate lists of different lengths.
-/

namespace ImpDichotomy.Complexity.NatListEqualityMachine

open Turing Computability MachineComposition

abbrev encoding := FoldMachine.listEncoding finEncodingNatBool

def entry (pair : ℕ × (ℕ × List ℕ)) : Bool := decide (pair.1=pair.2.2[pair.2.1]?.getD 0)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool
      (ProductMachine.encoding finEncodingNatBool encoding)) finEncodingBoolBool entry := by
  let ec := ProductMachine.encoding finEncodingNatBool encoding
  have hv := productFirstTotalComputableInPolyTime finEncodingNatBool ec
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool encoding)
  have hx := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool encoding)
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hd := MachineComposition.comp hl (optionGetDComputableInPolyTime finEncodingNatBool 0)
  simpa only [entry,Function.comp_def,ec] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd) natEqualityComputableInPolyTime

def equal (pair : List ℕ × List ℕ) : Bool :=
  decide (pair.1.length=pair.2.length) &&
    (IndexedContextMapMachine.mapFrom entry pair.2 0 pair.1).all id

noncomputable def equalComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding encoding) finEncodingBoolBool equal := by
  have hl := productFirstTotalComputableInPolyTime encoding encoding
  have hr := productSecondTotalComputableInPolyTime encoding encoding
  have hll := MachineComposition.comp hl (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hrl := MachineComposition.comp hr (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hn := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hll hrl)
    natEqualityComputableInPolyTime
  have hm := IndexedContextMapMachine.computableInPolyTime finEncodingNatBool finEncodingBoolBool
    encoding entry entryComputableInPolyTime
  have ha := MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime
  simpa only [equal,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn ha) BooleanListMachine.andComputableInPolyTime

theorem equal_eq_true (xs ys : List ℕ) : equal (xs,ys)=true ↔ xs=ys := by
  have hm : IndexedContextMapMachine.mapFrom entry ys 0 xs =
      List.ofFn (fun i : Fin xs.length => decide (xs.get i=ys[i.val]?.getD 0)) := by
    have h := RationalRowMachine.mapFrom_ofFn entry ys 0 xs.length xs.get
    rw [List.ofFn_get] at h
    simpa only [entry,Nat.zero_add] using h
  rw [equal, Bool.and_eq_true,decide_eq_true_eq,hm]
  constructor
  · rintro ⟨hlen,hall⟩
    apply List.ext_get hlen
    intro i hi hj
    have h := (List.all_eq_true.mp hall) _ (List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩)
    simpa only [id_eq,decide_eq_true_eq,List.get_eq_getElem,List.getElem?_eq_getElem hj,Option.getD_some] using h
  · rintro rfl
    refine ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp only [id_eq,List.get_eq_getElem,List.getElem?_eq_getElem i.isLt,Option.getD_some,decide_true]

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding encoding) finEncodingBoolBool
      (fun pair : List ℕ × List ℕ => decide (pair.1=pair.2)) := by
  have he (p : List ℕ × List ℕ) : equal p=decide (p.1=p.2) := by
    apply Bool.eq_iff_iff.mpr
    exact (equal_eq_true p.1 p.2).trans (by simp)
  exact { equalComputableInPolyTime with
    outputsFun p := by
      rw [← he p]
      exact equalComputableInPolyTime.outputsFun p }

end ImpDichotomy.Complexity.NatListEqualityMachine

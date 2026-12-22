import ImpDichotomy.Complexity.MachineListMembership

/-! # Actual first matching encoded-list index

An indexed map emits Boolean matchList paired with their binary positions. The
checked first-match scanner retains the first position. Absence has an
explicit false flag and zero placeholder; no numeric value determines a loop.
-/

namespace ImpDichotomy.Complexity.ListIndexOfMachine

open Turing Computability MachineComposition

variable {A : Type} [DecidableEq A]

def candidateEncoding : FinEncoding (Bool × ℕ) := ProductMachine.encoding finEncodingBoolBool finEncodingNatBool

def entry (pair : A × (ℕ × A)) : Bool × ℕ := (decide (pair.1=pair.2.2),pair.2.1)

def matchList (pair : List A × A) : List (Bool × ℕ) := IndexedContextMapMachine.mapFrom entry pair.2 0 pair.1

noncomputable def entryComputableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ea)) candidateEncoding entry := by
  let ec := ProductMachine.encoding finEncodingNatBool ea
  have ha := productFirstTotalComputableInPolyTime ea ec
  have hc := productSecondTotalComputableInPolyTime ea ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool ea)
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool ea)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha ht) heq
  simpa only [Function.comp_def, entry, candidateEncoding, ec] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hi

noncomputable def matchListComputableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ea)
      (FoldMachine.listEncoding candidateEncoding) matchList :=
  IndexedContextMapMachine.computableInPolyTime ea candidateEncoding ea entry (entryComputableInPolyTime ea heq)

def indexOf (pair : List A × A) : Bool × ℕ :=
  let found := FindFirstMachine.select Prod.fst (false,0) (matchList pair)
  (found.1,found.2.2)

noncomputable def computableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ea) candidateEncoding indexOf := by
  let ein := ProductMachine.encoding (FoldMachine.listEncoding ea) ea
  have hp := productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool
  have hfind := MachineComposition.comp (matchListComputableInPolyTime ea heq)
    (FindFirstMachine.computableInPolyTime candidateEncoding (false,0) Prod.fst hp)
  have hf := MachineComposition.comp hfind (productFirstTotalComputableInPolyTime finEncodingBoolBool candidateEncoding)
  have hv := MachineComposition.comp hfind (productSecondTotalComputableInPolyTime finEncodingBoolBool candidateEncoding)
  have hi := MachineComposition.comp hv (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  simpa only [Function.comp_def, indexOf, ein, candidateEncoding] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hi

theorem matchList_ofFn {n : ℕ} (g : Fin n → A) (a : A) :
    matchList (List.ofFn g,a) = List.ofFn (fun i => (decide (g i=a),i.val)) := by
  rw [matchList, RationalRowMachine.mapFrom_ofFn]
  simp only [entry, Nat.zero_add]

theorem indexOf_get (xs : List A) (hn : xs.Nodup) (i : Fin xs.length) :
    indexOf (xs,xs.get i) = (true,i.val) := by
  unfold indexOf
  have hm := matchList_ofFn xs.get (xs.get i)
  rw [List.ofFn_get] at hm
  rw [hm]
  have hfind := FindFirstMachine.select_first_ofFn Prod.fst (false,0)
    (fun j : Fin xs.length => (decide (xs.get j=xs.get i),j.val)) i (by simp) (by
      intro j hji
      change decide (xs.get j=xs.get i) = false
      apply decide_eq_false
      intro h
      exact (ne_of_lt hji) ((List.nodup_iff_injective_get.mp hn) h))
  rw [hfind]

theorem indexOf_absent (xs : List A) (a : A) (ha : a ∉ xs) : indexOf (xs,a) = (false,0) := by
  unfold indexOf
  have hm := matchList_ofFn xs.get a
  rw [List.ofFn_get] at hm
  rw [hm]
  have hfind := FindFirstMachine.select_all_false Prod.fst (false,0)
    (List.ofFn (fun i : Fin xs.length => (decide (xs.get i=a),i.val))) (by
      intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      change decide (xs.get i=a) = false
      apply decide_eq_false
      intro h
      exact ha (h ▸ List.get_mem xs i))
  rw [hfind]

noncomputable def natComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) finEncodingNatBool)
      candidateEncoding indexOf := computableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime

end ImpDichotomy.Complexity.ListIndexOfMachine

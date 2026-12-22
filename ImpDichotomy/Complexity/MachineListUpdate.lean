import ImpDichotomy.Complexity.MachineMatrixVector

/-! # Actual binary-index replacement in a delimited encoded list

The list scan determines its own number of iterations. Binary index equality
selects the new item; a numeric index outside the list leaves it unchanged.
-/

namespace ImpDichotomy.Complexity.ListUpdateMachine

open Turing Computability MachineComposition

variable {A : Type}

def entry (pair : A × (ℕ × (ℕ × A))) : A :=
  if pair.2.1 = pair.2.2.1 then pair.2.2.2 else pair.1

def update (pair : List A × (ℕ × A)) : List A :=
  IndexedContextMapMachine.mapFrom entry pair.2 0 pair.1

noncomputable def entryComputableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea
      (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool ea))) ea entry := by
  let ec := ProductMachine.encoding finEncodingNatBool ea
  let ei := ProductMachine.encoding finEncodingNatBool ec
  let ein := ProductMachine.encoding ea ei
  have hold := productFirstTotalComputableInPolyTime ea ei
  have hi := productSecondTotalComputableInPolyTime ea ei
  have hindex := MachineComposition.comp hi (productFirstTotalComputableInPolyTime finEncodingNatBool ec)
  have hc := MachineComposition.comp hi (productSecondTotalComputableInPolyTime finEncodingNatBool ec)
  have htarget := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool ea)
  have hnew := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool ea)
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hindex htarget)
    natEqualityComputableInPolyTime
  simpa only [Function.comp_def, entry, ein, ei, ec, decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime ein ea .separator htest hnew hold

noncomputable def computableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea)
      (ProductMachine.encoding finEncodingNatBool ea)) (FoldMachine.listEncoding ea) update :=
  IndexedContextMapMachine.computableInPolyTime ea ea (ProductMachine.encoding finEncodingNatBool ea) entry
    (entryComputableInPolyTime ea)

theorem update_ofFn {n : ℕ} (g : Fin n → A) (target : ℕ) (a : A) :
    update (List.ofFn g,(target,a)) = List.ofFn (fun i => if i.val = target then a else g i) := by
  rw [update, RationalRowMachine.mapFrom_ofFn]
  simp only [entry, Nat.zero_add]

@[simp] theorem update_length (xs : List A) (target : ℕ) (a : A) :
    (update (xs,(target,a))).length = xs.length := by
  have h := update_ofFn xs.get target a
  rw [List.ofFn_get] at h
  rw [h, List.length_ofFn]

theorem update_ofFn_fin {n : ℕ} (g : Fin n → A) (target : Fin n) (a : A) :
    update (List.ofFn g,(target.val,a)) = List.ofFn (Function.update g target a) := by
  rw [update_ofFn]
  apply congrArg List.ofFn
  funext i
  by_cases hi : i = target
  · subst i; simp
  · have hv : i.val ≠ target.val := fun h => hi (Fin.ext h)
    simp [hi,hv]

theorem update_getElem?_inside (xs : List A) (target : ℕ) (a : A) (i : ℕ) (hi : i < xs.length) :
    (update (xs,(target,a)))[i]? = some (if i = target then a else xs[i]) := by
  have h := update_ofFn xs.get target a
  rw [List.ofFn_get] at h
  rw [h]
  simp only [List.getElem?_ofFn, hi, ↓reduceDIte, List.get_eq_getElem]

theorem mem_update {xs : List A} {target : ℕ} {a b : A} (hb : b ∈ update (xs,(target,a))) :
    b = a ∨ b ∈ xs := by
  have h := update_ofFn xs.get target a
  rw [List.ofFn_get] at h
  rw [h] at hb
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
  by_cases hit : i.val = target
  · exact Or.inl (by simpa only [if_pos hit] using hi.symm)
  · have heq : xs.get i = b := by simpa only [if_neg hit] using hi
    exact Or.inr (heq ▸ List.get_mem xs i)

end ImpDichotomy.Complexity.ListUpdateMachine

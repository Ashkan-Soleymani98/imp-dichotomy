import ImpDichotomy.Complexity.MachineListMembership

/-! # Actual last-occurrence-preserving encoded list deduplication

A reversed input scan prepends an item only when the checked membership
machine says it is absent. The accumulator contains only original encoded
items, and every prefix occupies at most the original list-and-state length.
The output is exactly Lean's `List.dedup`, including its order convention.
-/

namespace ImpDichotomy.Complexity.ListDedupMachine

open Turing Computability MachineComposition

variable {A : Type} [DecidableEq A]

def step (pair : A × List A) : List A :=
  if ListMembershipMachine.contains (pair.2,pair.1) then pair.2 else pair.1 :: pair.2

noncomputable def stepComputableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (FoldMachine.listEncoding ea)) (FoldMachine.listEncoding ea) step := by
  let ein := ProductMachine.encoding ea (FoldMachine.listEncoding ea)
  have htest := MachineComposition.comp (productSwapComputableInPolyTime ea (FoldMachine.listEncoding ea))
    (ListMembershipMachine.containsComputableInPolyTime ea heq)
  have hstate := productSecondTotalComputableInPolyTime ea (FoldMachine.listEncoding ea)
  have hnew := EncodedListReverseMachine.stepComputableInPolyTime ea
  simpa only [Function.comp_def, step, ein, EncodedListReverseMachine.step] using
    ConditionalMachine.branchComputableInPolyTime ein (FoldMachine.listEncoding ea) .separator htest hstate hnew

theorem fold_encoded_length (ea : FinEncoding A) (xs initial : List A) :
    (FoldMachine.encodeList ea (FoldMachine.fold step xs initial)).length ≤
      (FoldMachine.encodeList ea xs).length+(FoldMachine.encodeList ea initial).length := by
  induction xs generalizing initial with
  | nil => simp only [FoldMachine.fold_nil, FoldMachine.encodeList_nil, List.length_nil, Nat.zero_add, le_refl]
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    by_cases h : a ∈ initial
    · have hs : step (a,initial) = initial := by simp [step,ListMembershipMachine.contains,h]
      rw [hs]
      have hh := ih initial
      simp only [FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons]
      omega
    · have hs : step (a,initial) = a :: initial := by simp [step,ListMembershipMachine.contains,h]
      rw [hs]
      have hh := ih (a :: initial)
      simp only [FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons] at hh ⊢
      omega

theorem prefixSizeBound (ea : FinEncoding A) :
    FoldMachine.PrefixSizeBound ea (FoldMachine.listEncoding ea) step Polynomial.X := by
  intro xs initial before after hdecomp
  have h := fold_encoded_length ea before initial
  rw [FoldMachine.inputEncoding, ProductMachine.encoding_length]
  simp only [Polynomial.eval_X]
  change (FoldMachine.encodeList ea (FoldMachine.fold step before initial)).length ≤
    (FoldMachine.encodeList ea xs).length+(FoldMachine.encodeList ea initial).length+1
  rw [hdecomp, FoldMachine.encodeList_append, List.length_append]
  omega

theorem fold_reverse_eq_dedup (xs : List A) : FoldMachine.fold step xs.reverse [] = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, FoldMachine.fold_append, FoldMachine.fold_cons, FoldMachine.fold_nil, ih, List.dedup_cons']
    simp [step,ListMembershipMachine.contains]

noncomputable def computableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) (FoldMachine.listEncoding ea) List.dedup := by
  have hr := EncodedListReverseMachine.computableInPolyTime ea
  have hf := foldComputableInPolyTime ea (FoldMachine.listEncoding ea) step (stepComputableInPolyTime ea heq)
    Polynomial.X (prefixSizeBound ea)
  have hs := foldFromFixedComputableInPolyTime ea (FoldMachine.listEncoding ea) step [] hf
  simpa only [Function.comp_def, fold_reverse_eq_dedup] using MachineComposition.comp hr hs

end ImpDichotomy.Complexity.ListDedupMachine

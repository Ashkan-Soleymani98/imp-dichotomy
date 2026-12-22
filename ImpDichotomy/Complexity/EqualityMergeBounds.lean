import ImpDichotomy.Complexity.MachineEqualityMergeStep

/-!
# Unconditional encoded prefix bounds for equality merging

A merge retains the vector length. Each output label is either an old
label or the right endpoint's old label/fallback index. Thus all labels
remain bounded by the original encoded input width, even on arbitrary
unvalidated edges. The whole accumulator has a quadratic prefix bound.
-/

namespace ImpDichotomy.Complexity.EqualityMergeMachine

open Turing Computability

def WidthBound (bound : ℕ) (labels : List ℕ) : Prop :=
  ∀ value ∈ labels, (encodeNat value).length ≤ bound

theorem read_width {bound : ℕ} {labels : List ℕ} (hlabels : WidthBound bound labels)
    (index : ℕ) (hindex : (encodeNat index).length ≤ bound) :
    (encodeNat (read labels index)).length ≤ bound := by
  cases hget : labels[index]? with
  | none => simpa only [read, hget, Option.getD_none] using hindex
  | some value =>
    simpa only [read, hget, Option.getD_some] using hlabels value (List.mem_of_getElem? hget)

theorem merge_width {bound : ℕ} {labels : List ℕ} (hlabels : WidthBound bound labels)
    (edge : Edge) (hedge : (encodeNat edge.2).length ≤ bound) : WidthBound bound (merge labels edge) := by
  intro value hvalue
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hvalue
  by_cases h : old = read labels edge.1
  · simpa only [if_pos h] using read_width hlabels edge.2 hedge
  · simpa only [if_neg h] using hlabels old hold

theorem run_width {bound : ℕ} (edges : List Edge) {labels : List ℕ}
    (hlabels : WidthBound bound labels)
    (hedges : ∀ edge ∈ edges, (encodeNat edge.2).length ≤ bound) :
    WidthBound bound (run edges labels) := by
  induction edges generalizing labels with
  | nil => exact hlabels
  | cons edge edges ih =>
    exact ih (merge_width hlabels edge (hedges edge List.mem_cons_self))
      (fun pair hp => hedges pair (List.mem_cons_of_mem _ hp))

theorem encoded_length_of_width {bound : ℕ} {labels : List ℕ} (hlabels : WidthBound bound labels) :
    (labelEncoding.encode labels).length ≤ labels.length * (bound + 1) := by
  have h := FoldMachine.encodeList_map_length_le finEncodingNatBool id labels bound hlabels
  simpa only [List.map_id, labelEncoding] using h

theorem prefixSizeBound : FoldMachine.PrefixSizeBound edgeEncoding labelEncoding step
    (Polynomial.X * (Polynomial.X + 1)) := by
  intro edges labels before after hdecomp
  let N := ((FoldMachine.inputEncoding edgeEncoding labelEncoding).encode (edges, labels)).length
  have hN : N = (FoldMachine.encodeList edgeEncoding edges).length + (labelEncoding.encode labels).length + 1 :=
    ProductMachine.encoding_length _ _ _
  have hlabels : (labelEncoding.encode labels).length ≤ N := by omega
  have hcount : labels.length ≤ N :=
    (FoldMachine.length_le_encodeList_length finEncodingNatBool labels).trans hlabels
  have hinitial : WidthBound N labels := by
    intro value hv
    exact (FoldMachine.item_length_le_encodeList_length finEncodingNatBool labels value hv).trans hlabels
  have hbefore : (FoldMachine.encodeList edgeEncoding before).length ≤ N := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append] at hN
    omega
  have hedge : ∀ edge ∈ before, (encodeNat edge.2).length ≤ N := by
    intro edge he
    have hitem := (FoldMachine.item_length_le_encodeList_length edgeEncoding before edge he).trans hbefore
    rw [edgeEncoding, ProductMachine.encoding_length] at hitem
    change (encodeNat edge.1).length + (encodeNat edge.2).length + 1 ≤ N at hitem
    omega
  have hout := encoded_length_of_width (run_width before hinitial hedge)
  rw [run_length] at hout
  have hmul := Nat.mul_le_mul_right (N + 1) hcount
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hout.trans hmul

end ImpDichotomy.Complexity.EqualityMergeMachine

import ImpDichotomy.Complexity.MachineRowReductionStep

/-! # Reachable original-matrix invariant for total outer elimination

After any actual input prefix the basis is the existing row reducer applied
to the current equal-width segment of original row values. A width change
starts a new segment. Thus every reachable basis has genuine original-minor
bounds, even for ragged or unreduced source data.
-/

namespace ImpDichotomy.Complexity.RowReductionMachine

open Turing Computability
open LinearAlgebra RationalRowMachine

def Represented (state : State) (N count : ℕ) : Prop :=
  ∃ n : ℕ, ∃ rows : List (Row n),
    state.1 = List.replicate n () ∧
    state.2 = RowInsertionMachine.canonicalBasis (rowReduce rows) ∧
    n ≤ N ∧ rows.length ≤ count ∧
    (∀ r ∈ rows, ∀ j, (r j).num.natAbs ≤ 2^N) ∧
    (∀ r ∈ rows, ∀ j, (r j).den ≤ 2^N)

private theorem canonicalize_cast {n : ℕ} (row : RowData) (hlen : row.length = n) :
    canonicalize row = canonicalRow (fun i : Fin n => (row.get ⟨i.val, by omega⟩).value) := by
  apply List.ext_getElem
  · simp only [canonicalize_length, canonicalRow, List.length_ofFn, hlen]
  · intro i hi hi'
    simp only [canonicalize, List.getElem_map, canonicalRow, List.getElem_ofFn]
    rfl

theorem step_represented (row : RowData) (state : State) (N count : ℕ)
    (hrep : Represented state N count)
    (hword : (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ N) :
    Represented (step (row,state)) N (count+1) := by
  obtain ⟨n, rows, hcols, hbasis, hn, hcount, hnum, hden⟩ := hrep
  by_cases hwidth : row.length = n
  · let r : Row n := fun i => (row.get ⟨i.val, by omega⟩).value
    have hcanon : canonicalize row = canonicalRow r := canonicalize_cast row hwidth
    have hnew (i : Fin n) : (r i).num.natAbs ≤ 2^N ∧ (r i).den ≤ 2^N :=
      rowValues_magnitudes row N hword ⟨i.val, by omega⟩
    have heq : step (row,state) = (List.replicate n (),
        RowInsertionMachine.canonicalBasis (rowReduce (r :: rows))) := by
      rw [step, hcols, hbasis, columns_eq_replicate, hwidth, List.length_replicate, if_pos rfl, hcanon,
        RowInsertionMachine.insert_canonical]
      rfl
    rw [heq]
    refine ⟨n, r :: rows, rfl, rfl, hn, by simpa only [List.length_cons] using Nat.add_le_add_right hcount 1, ?_, ?_⟩
    · intro a ha j
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (hnew j).1
      · exact hnum a ha j
    · intro a ha j
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (hnew j).2
      · exact hden a ha j
  · let r := rowValues row
    have hcanon : canonicalize row = canonicalRow r := canonicalize_rowData row
    have heq : step (row,state) = (List.replicate row.length (),
        RowInsertionMachine.canonicalBasis (rowReduce [r])) := by
      rw [step, hcols, hbasis, columns_eq_replicate, List.length_replicate, if_neg hwidth, hcanon]
      exact congrArg (fun basis => (List.replicate row.length (),basis)) (RowInsertionMachine.insert_canonical [] r)
    rw [heq]
    refine ⟨row.length, [r], rfl, rfl,
      (FoldMachine.length_le_encodeList_length RawFractionMachine.encoding row).trans hword, by simp, ?_, ?_⟩
    · intro a ha j
      have heq : a = r := List.mem_singleton.mp ha
      subst a
      exact (rowValues_magnitudes row N hword j).1
    · intro a ha j
      have heq : a = r := List.mem_singleton.mp ha
      subst a
      exact (rowValues_magnitudes row N hword j).2

theorem fold_represented (xs : List RowData) (N : ℕ)
    (hword : ∀ row ∈ xs, (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ N) :
    Represented (FoldMachine.fold step xs ([],[])) N xs.length := by
  induction xs using List.reverseRecOn generalizing N with
  | nil =>
    refine ⟨0, [], rfl, rfl, Nat.zero_le _, le_rfl, ?_, ?_⟩ <;> simp
  | append_singleton xs row ih =>
    have hxs := ih N (fun r hr => hword r (List.mem_append_left _ hr))
    have hr := hword row (List.mem_append_right _ (List.mem_singleton_self _))
    have h := step_represented row (FoldMachine.fold step xs ([],[])) N xs.length hxs hr
    simpa only [FoldMachine.fold_append, FoldMachine.fold_cons, FoldMachine.fold_nil,
      List.length_append, List.length_singleton] using h

end ImpDichotomy.Complexity.RowReductionMachine

import ImpDichotomy.Algebra.SmoothDigraphComponents

/-!
# Finite smooth-subgraph existence

A nonempty finite vertex subset with an internal successor at every vertex
contains a nonempty smooth induced subgraph. The dual statement uses internal
predecessors. These are the nonemptiness facts in Proposition 3.2(iii).
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type}

theorem exists_periodic_point [Finite D] (f : D → D) (a : D) :
    ∃ x : D, ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  have aux (m n : ℕ) (hmn : m < n) (heq : f^[m] a = f^[n] a) :
      ∃ x : D, ∃ r : ℕ, 0 < r ∧ f^[r] x = x := by
    refine ⟨f^[m] a, n - m, by omega, ?_⟩
    calc
      f^[n - m] (f^[m] a) = f^[(n - m) + m] a := (Function.iterate_add_apply _ _ _ _).symm
      _ = f^[n] a := by rw [Nat.sub_add_cancel (by omega : m ≤ n)]
      _ = f^[m] a := heq.symm
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux m n hlt heq
  · exact aux n m hgt heq.symm

theorem exists_nonempty_smooth_subset [Fintype D] {E : Set (D × D)} {B : Set D}
    (hBne : B.Nonempty) (hout : ∀ a ∈ B, ∃ b ∈ B, (a, b) ∈ E) :
    ∃ C : Set D, C ⊆ B ∧ C.Nonempty ∧ SmoothOn E C := by
  classical
  have hnext (a : B) : ∃ b : B, (a.val, b.val) ∈ E := by
    obtain ⟨b, hb, hab⟩ := hout a.val a.property
    exact ⟨⟨b, hb⟩, hab⟩
  choose next hnext using hnext
  obtain ⟨a, ha⟩ := hBne
  obtain ⟨x, n, hn, hperiod⟩ := exists_periodic_point next (⟨a, ha⟩ : B)
  let C : Set D := {z | ∃ i : ℕ, (next^[i] x).val = z}
  have hCB : C ⊆ B := by
    rintro z ⟨i, rfl⟩
    exact (next^[i] x).property
  refine ⟨C, hCB, ⟨x.val, 0, rfl⟩, ?_⟩
  rintro z ⟨i, rfl⟩
  constructor
  · refine ⟨(next (next^[i] x)).val, ⟨i + 1, ?_⟩, hnext (next^[i] x)⟩
    rw [Function.iterate_succ_apply']
  · cases i with
    | zero =>
      have hpred : next (next^[n - 1] x) = x := by
        rw [← Function.iterate_succ_apply' next (n - 1) x,
          Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n), hperiod]
      refine ⟨(next^[n - 1] x).val, ⟨n - 1, rfl⟩, ?_⟩
      simpa only [Function.iterate_zero_apply, hpred] using hnext (next^[n - 1] x)
    | succ i =>
      refine ⟨(next^[i] x).val, ⟨i, rfl⟩, ?_⟩
      simpa only [Function.iterate_succ_apply'] using hnext (next^[i] x)

theorem SmoothOn.flip {E : Set (D × D)} {B : Set D} (h : SmoothOn E B) :
    SmoothOn (flipRelation E) B := by
  intro a ha
  exact ⟨(h a ha).2, (h a ha).1⟩

theorem exists_nonempty_smooth_subset_of_incoming [Fintype D]
    {E : Set (D × D)} {B : Set D} (hBne : B.Nonempty)
    (hin : ∀ a ∈ B, ∃ b ∈ B, (b, a) ∈ E) :
    ∃ C : Set D, C ⊆ B ∧ C.Nonempty ∧ SmoothOn E C := by
  obtain ⟨C, hCB, hCne, hC⟩ := exists_nonempty_smooth_subset (E := flipRelation E) hBne hin
  exact ⟨C, hCB, hCne, hC.flip⟩

theorem smoothPart_nonempty_of_outgoing [Fintype D] {E : Set (D × D)} {B : Set D}
    (hBne : B.Nonempty) (hout : ∀ a ∈ B, ∃ b ∈ B, (a, b) ∈ E) :
    (smoothPart E B).Nonempty := by
  obtain ⟨C, hCB, hCne, hC⟩ := exists_nonempty_smooth_subset hBne hout
  exact hCne.mono (subset_smoothPart hCB hC)

theorem smoothPart_nonempty_of_incoming [Fintype D] {E : Set (D × D)} {B : Set D}
    (hBne : B.Nonempty) (hin : ∀ a ∈ B, ∃ b ∈ B, (b, a) ∈ E) :
    (smoothPart E B).Nonempty := by
  obtain ⟨C, hCB, hCne, hC⟩ := exists_nonempty_smooth_subset_of_incoming hBne hin
  exact hCne.mono (subset_smoothPart hCB hC)

end ImpDichotomy.Algebra.SmoothDigraph

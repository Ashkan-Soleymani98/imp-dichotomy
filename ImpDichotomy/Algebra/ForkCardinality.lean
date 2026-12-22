import ImpDichotomy.Algebra.ForkRelations
import ImpDichotomy.Algebra.HyperplaneIntersections

/-! Cardinality and properness of the actual auxiliary fork relation. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {n : ℕ}

omit [Fintype D] in
theorem forkRelation_proper_of_functionality
    {R : Set (Fin (n + 4) → D)}
    (hfunctional : ∀ a ∈ R, ∀ b ∈ R,
      a 1 = a 2 → b 1 = b 2 →
      (∀ q, q ≠ Fin.last (n + 3) → a q = b q) → a = b) :
    forkRelation R ≠ Set.univ := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  let a : Fin (n + 4) → D := fun q => if q = Fin.last (n + 3) then y else x
  have h0 : (0 : Fin (n + 4)) ≠ Fin.last (n + 3) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  have h1 : (1 : Fin (n + 4)) ≠ Fin.last (n + 3) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_last]
    omega
  have hprev : (Fin.last (n + 2)).castSucc ≠ Fin.last (n + 3) := by
    simp only [ne_eq, Fin.ext_iff, Fin.coe_castSucc, Fin.val_last]
    omega
  intro hfull
  have ha : a ∈ forkRelation R := hfull.symm ▸ Set.mem_univ _
  have hfirst : a 0 = a 1 := by simp only [a, if_neg h0, if_neg h1]
  have heq := forkRelation_last_eq_of_first_eq hfunctional ha hfirst
  exact hxy (by simpa only [a, if_neg hprev, if_pos rfl] using heq)

theorem forkRelation_card_interval
    {R : Set (Fin (n + 4) → D)}
    (hproj : ((fun a : Fin (n + 4) → D => Fin.tail a) '' R) = Set.univ)
    (hfork : ∃ a ∈ R, ∃ b ∈ R,
      (∀ q, q ≠ Fin.last (n + 3) → a q = b q) ∧
        a (Fin.last (n + 3)) ≠ b (Fin.last (n + 3)))
    (hfunctional : ∀ a ∈ R, ∀ b ∈ R,
      a 1 = a 2 → b 1 = b 2 →
      (∀ q, q ≠ Fin.last (n + 3) → a q = b q) → a = b) :
    Fintype.card D ^ (n + 3) < (forkRelation R).ncard ∧
      (forkRelation R).ncard < Fintype.card D ^ (n + 4) := by
  have hne : (Fin.last (n + 2)).castSucc ≠ Fin.last (n + 3) := by
    simp only [ne_eq, Fin.ext_iff, Fin.coe_castSucc, Fin.val_last]
    omega
  have hsubset := forkRelation_contains_last_equality hproj
  obtain ⟨a, ha, hout⟩ := forkRelation_has_outside_last_equality hfork
  have hstrict : coordinateHyperplane (D := D) (Fin.last (n + 2)).castSucc
      (Fin.last (n + 3)) ⊂ forkRelation R := by
    refine ⟨hsubset, ?_⟩
    intro hback
    exact hout (hback ha)
  refine ⟨?_, ?_⟩
  · simpa only [coordinateHyperplane_ncard _ _ hne] using Set.ncard_lt_ncard hstrict
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Set.ncard_lt_card (forkRelation_proper_of_functionality hfunctional)

omit [Nontrivial D] in
theorem forkRelation_identified_card_le
    {R : Set (Fin (n + 4) → D)}
    (hfunctional : ∀ a ∈ R, ∀ b ∈ R,
      a 1 = a 2 → b 1 = b 2 →
      (∀ q, q ≠ Fin.last (n + 3) → a q = b q) → a = b) :
    (forkRelation R ∩ coordinateHyperplane 0 1).ncard ≤ Fintype.card D ^ (n + 2) := by
  have hsubset : forkRelation R ∩ coordinateHyperplane 0 1 ⊆
      coordinateHyperplane 0 1 ∩
        coordinateHyperplane (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) := by
    intro a ha
    exact ⟨ha.2, forkRelation_last_eq_of_first_eq hfunctional ha.1 ha.2⟩
  have hcard := doubleHyperplane_ncard (D := D)
    (0 : Fin (n + 4)) 1 (Fin.last (n + 2)).castSucc (Fin.last (n + 3))
    (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega)
    (by simp only [ne_eq, Fin.ext_iff, Fin.coe_castSucc, Fin.val_last, Fin.val_one]; omega)
    (by simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_one]; omega)
    (by simp only [ne_eq, Fin.ext_iff, Fin.coe_castSucc, Fin.val_last]; omega)
  exact (Set.ncard_le_ncard hsubset).trans hcard.le

omit [Nontrivial D] in
theorem not_card_power_of_strict_interval {m N : ℕ} (hbase : 1 < Fintype.card D)
    (hlower : Fintype.card D ^ m < N) (hupper : N < Fintype.card D ^ (m + 1)) :
    ¬ ∃ e : ℕ, N = Fintype.card D ^ e := by
  rintro ⟨e, rfl⟩
  have hme : m < e := (Nat.pow_lt_pow_iff_right hbase).mp hlower
  have hem : e < m + 1 := (Nat.pow_lt_pow_iff_right hbase).mp hupper
  omega

end ImpDichotomy.Algebra.OperationClone

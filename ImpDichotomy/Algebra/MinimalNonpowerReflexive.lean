import ImpDichotomy.Algebra.ForkCardinality
import ImpDichotomy.Algebra.DiagonalPropagation
import ImpDichotomy.Algebra.HomogeneousRelations

/-!
# Least non-power invariants of arity at least four are totally reflexive

Pinsker math/0211420, Lemmas 2.1.9--2.1.11. The auxiliary relation is
constructed by an actual existential conjunction, and its incompatible
equality-slice cardinalities yield the contradiction. No clone or relation
classification theorem is supplied as a hypothesis.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {n : ℕ}

theorem nonpower_identified_all_max
    (C : OperationClone D) (hc : C.ContainsConstants)
    {R : Set (Fin (n + 4) → D)} (hR : C.Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hminimal : ∀ m < n + 4, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e) :
    ∀ i j : Fin (n + 4), i ≠ j →
      (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ (n + 3) := by
  have hproj := nonpower_proper_projection_full C hc hR hnot hminimal
  have h12 : (1 : Fin (n + 4)) ≠ 2 := by
    norm_num [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 4 by omega)]
  have h01 : (0 : Fin (n + 4)) ≠ 1 := by simp
  have h02 : (0 : Fin (n + 4)) ≠ 2 := by
    norm_num [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 4 by omega)]
  have hlast1 : Fin.last (n + 3) ≠ (1 : Fin (n + 4)) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_one]
    omega
  have hlast2 : Fin.last (n + 3) ≠ (2 : Fin (n + 4)) := by
    norm_num [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 4 by omega)]
    omega
  have hvalues := identified_card_two_values C hR hminimal (1 : Fin (n + 4)) 2 0
    h12 h01 h02
    (hproj (n + 3) (by omega) (0 : Fin (n + 4)).succAbove
      (Fin.succAbove_right_injective (p := (0 : Fin (n + 4)))))
  have hmax : (R ∩ coordinateHyperplane 1 2).ncard = Fintype.card D ^ (n + 3) := by
    rcases hvalues with hsmall | hlarge
    · exfalso
      have hfunctional : ∀ a ∈ R, ∀ b ∈ R,
          a 1 = a 2 → b 1 = b 2 →
          (∀ q, q ≠ Fin.last (n + 3) → a q = b q) → a = b := by
        intro a ha b hb ha12 hb12 hab
        exact identified_eq_of_agree_off_of_small_card (1 : Fin (n + 4)) 2
          (Fin.last (n + 3)) h12 hlast1 hlast2
          (hproj (n + 3) (by omega) (Fin.last (n + 3)).succAbove
            (Fin.succAbove_right_injective (p := Fin.last (n + 3))))
          hsmall ha hb ha12 hb12 hab
      have htail : ((fun a : Fin (n + 4) → D => Fin.tail a) '' R) = Set.univ :=
        hproj (n + 3) (by omega) (0 : Fin (n + 4)).succAbove
          (Fin.succAbove_right_injective (p := (0 : Fin (n + 4))))
      have hfork := nonpower_coordinate_fork C hR hnot hminimal (Fin.last (n + 3))
      obtain ⟨hlower, hupper⟩ := forkRelation_card_interval htail hfork hfunctional
      have hnotS := not_card_power_of_strict_interval Fintype.one_lt_card hlower hupper
      have hS := forkRelation_invariant hR
      have hprojS := nonpower_proper_projection_full C hc hS hnotS hminimal
      have hsubset := forkRelation_contains_last_equality htail
      have hlastne : (Fin.last (n + 2)).castSucc ≠ Fin.last (n + 3) := by
        simp only [ne_eq, Fin.ext_iff, Fin.coe_castSucc, Fin.val_last]
        omega
      have hlastcard : (forkRelation R ∩
          coordinateHyperplane (Fin.last (n + 2)).castSucc (Fin.last (n + 3))).ncard =
          Fintype.card D ^ (n + 3) := by
        have heq : forkRelation R ∩
            coordinateHyperplane (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) =
            coordinateHyperplane (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) :=
          Set.Subset.antisymm Set.inter_subset_right (fun _ ha => ⟨hsubset ha, ha⟩)
        rw [heq, coordinateHyperplane_ncard _ _ hlastne]
      have hfirstcard := identified_all_max_of_one C hS hminimal hprojS
        (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) hlastne hlastcard 0 1 h01
      have hle := forkRelation_identified_card_le hfunctional
      rw [hfirstcard] at hle
      have hlt : Fintype.card D ^ (n + 2) < Fintype.card D ^ (n + 3) :=
        (Nat.pow_lt_pow_iff_right Fintype.one_lt_card).mpr (by omega)
      exact (not_le_of_gt hlt) hle
    · exact hlarge
  exact identified_all_max_of_one C hR hminimal hproj 1 2 h12 hmax

theorem nonpower_totallyReflexive
    (C : OperationClone D) (hc : C.ContainsConstants)
    {R : Set (Fin (n + 4) → D)} (hR : C.Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hminimal : ∀ m < n + 4, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e) : TotallyReflexive R := by
  classical
  intro a hnoninj
  unfold Function.Injective at hnoninj
  push_neg at hnoninj
  obtain ⟨i, j, heq, hij⟩ := hnoninj
  have hfull := identified_eq_hyperplane_of_max_card hij
    (nonpower_identified_all_max C hc hR hnot hminimal i j hij)
  have ha : a ∈ R ∩ coordinateHyperplane i j := hfull.symm ▸ heq
  exact ha.1

end ImpDichotomy.Algebra.OperationClone

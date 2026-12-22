import ImpDichotomy.CSP.CentralFamilyEssentiality

/-!
# Finite pairwise-intersecting centers have a common point

This is the central case of Zhuk Theorem 7.33. An actual inclusion-minimal
empty subfamily of at least three centers would make the diagonal relation
an essential relation for that family. The proved family-center exclusion
rules it out. Empty centers are detected by allowing the two indices of
the obstruction to coincide; an empty family is handled by the explicit
nonempty ambient carrier.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I : Type} [Finite D] [Nonempty D] [Fintype I] {r : ℕ}

theorem centers_intersection_nonempty_of_pairwise
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (C : I → Set D) (hC : ∀ i, IsCenter w (C i))
    (hpair : ∀ i j, (C i ∩ C j).Nonempty) : ∃ a, ∀ i, a ∈ C i := by
  classical
  by_contra hnone
  let bad : Set (Finset I) := {S | ¬ ∃ a, ∀ i ∈ S, a ∈ C i}
  have hbad : bad.Nonempty := ⟨Finset.univ, by
    simpa only [bad, Set.mem_setOf_eq, Finset.mem_univ, forall_const] using hnone⟩
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image bad Finset.card (Set.toFinite _) hbad
  have hthree : 3 ≤ S.card := by
    by_contra hlt
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with hzero | hone | htwo
    · have heq : S = ∅ := Finset.card_eq_zero.mp hzero
      exact hS ⟨Classical.arbitrary D, by simp [heq]⟩
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
      obtain ⟨a, ha, _⟩ := hpair i i
      apply hS
      exact ⟨a, by simpa only [hi, Finset.mem_singleton, forall_eq] using ha⟩
    · obtain ⟨i, j, _, heq⟩ := Finset.card_eq_two.mp htwo
      obtain ⟨a, hai, haj⟩ := hpair i j
      apply hS
      refine ⟨a, ?_⟩
      intro k hk
      have hk' : k = i ∨ k = j := by simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hk
      rcases hk' with rfl | rfl
      · exact hai
      · exact haj
  let R : Set (S → D) := Set.range (fun a : D => fun _ : S => a)
  have hR : IsSubuniverse (powerOperation w) R := by
    intro rows hrows
    choose a ha using hrows
    exact ⟨w a, funext (fun i => congrArg w (funext (fun j => congrFun (ha j) i)))⟩
  have hE : FamilyEssential (fun i : S => C i.val) R := by
    constructor
    · intro row hrow hall
      obtain ⟨a, ha⟩ := hrow
      apply hS
      refine ⟨a, ?_⟩
      intro i hi
      have h := hall ⟨i, hi⟩
      simpa only [← ha] using h
    · intro i
      have hproper : ∃ a, ∀ j ∈ S.erase i.val, a ∈ C j := by
        by_contra hempty
        have hmin' : S.card ≤ (S.erase i.val).card := hmin _ hempty
        have hlt := Finset.card_erase_lt_of_mem i.property
        omega
      obtain ⟨a, ha⟩ := hproper
      refine ⟨fun _ => a, ⟨a, rfl⟩, ?_⟩
      intro j hji
      exact ha j.val (Finset.mem_erase.mpr
        ⟨fun heq => hji (Subtype.ext heq), j.property⟩)
  have hcard : 3 ≤ Fintype.card S := by simpa only [Fintype.card_coe] using hthree
  exact false_of_familyEssential_centers hw hr (fun i : S => hC i.val) hR hE hcard

theorem centers_empty_iff_pair_empty
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (C : I → Set D) (hC : ∀ i, IsCenter w (C i)) :
    (¬ ∃ a, ∀ i, a ∈ C i) ↔ ∃ i j, ¬ (C i ∩ C j).Nonempty := by
  classical
  constructor
  · intro hempty
    by_contra hpair
    push_neg at hpair
    exact hempty (centers_intersection_nonempty_of_pairwise hw hr C hC hpair)
  · rintro ⟨i, j, hij⟩ ⟨a, ha⟩
    exact hij ⟨a, ha i, ha j⟩

end ImpDichotomy.CSP.AlgebraicReductions

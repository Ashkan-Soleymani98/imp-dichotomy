import ImpDichotomy.CSP.NonlinearHelly

/-!
# The nonlinear mixed-family intersection step

This is the final intersection argument in Zhuk Theorem 8.26 for nonlinear
types. A jointly feasible family of one nonabsorbing type and one further
nonlinear set have a common point whenever every pair involving the
further set does. The proof uses actual minimal empty subfamilies; all
nonemptiness premises are explicit.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D I : Type} {r : ℕ}

theorem familyIntersection_nonempty_of_card_le_two [Nonempty D]
    (B : I → Set D) (S : Finset I) (hcard : S.card ≤ 2)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, (B i ∩ B j).Nonempty) :
    (familyIntersection B S).Nonempty := by
  classical
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · have heq : S = ∅ := Finset.card_eq_zero.mp hzero
    exact ⟨Classical.arbitrary D, by simp [heq, familyIntersection]⟩
  · obtain ⟨i, heq⟩ := Finset.card_eq_one.mp hone
    have hi : i ∈ S := by simp [heq]
    obtain ⟨d, hdi, _⟩ := hpair i hi i hi
    exact ⟨d, by simpa only [familyIntersection, Set.mem_setOf_eq, heq,
      Finset.mem_singleton, forall_eq] using hdi⟩
  · obtain ⟨i, j, _, heq⟩ := Finset.card_eq_two.mp htwo
    have hi : i ∈ S := by simp [heq]
    have hj : j ∈ S := by simp [heq]
    obtain ⟨d, hdi, hdj⟩ := hpair i hi j hj
    refine ⟨d, ?_⟩
    intro k hk
    have hk' : k = i ∨ k = j := by simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl
    · exact hdi
    · exact hdj

theorem nonlinear_mixed_family_intersection_nonempty [Fintype D] [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kindB kindC : ReductionKind} (B : I → Set D) (C : Set D)
    (hB : ∀ i, HasNonlinearType kindB w (B i)) (hC : HasNonlinearType kindC w C)
    (hkind : kindB ≠ .absorbing) (hBne : ∃ d, ∀ i, d ∈ B i) (hCne : C.Nonempty)
    (hpair : ∀ i, (B i ∩ C).Nonempty) :
    ∃ d ∈ C, ∀ i, d ∈ B i := by
  classical
  letI : Nonempty D := ⟨hCne.choose⟩
  let sets : Option I → Set D := fun i => i.elim C B
  let kinds : Option I → ReductionKind := fun i => i.elim kindC (fun _ => kindB)
  have htypes : ∀ i, HasNonlinearType (kinds i) w (sets i) := by
    intro i
    cases i with
    | none => exact hC
    | some i => exact hB i
  have hpairs : ∀ i j, (sets i ∩ sets j).Nonempty := by
    intro i j
    cases i with
    | none =>
        cases j with
        | none => exact hCne.mono (fun _ hd => ⟨hd, hd⟩)
        | some j => simpa only [sets, Option.elim, Set.inter_comm] using hpair j
    | some i =>
        cases j with
        | none => exact hpair i
        | some j =>
            obtain ⟨d, hd⟩ := hBne
            exact ⟨d, hd i, hd j⟩
  by_contra hnone
  have hempty : ¬ (familyIntersection sets Finset.univ).Nonempty := by
    rintro ⟨d, hd⟩
    exact hnone ⟨d, hd none (Finset.mem_univ _), fun i => hd (some i) (Finset.mem_univ _)⟩
  obtain ⟨S, _, _, hminimal, hcase⟩ :=
    nonlinear_empty_family_has_classified_obstruction hw hr sets kinds htypes Finset.univ hempty
  rcases hcase with hsmall | hbinary
  · exact hminimal.1 (familyIntersection_nonempty_of_card_le_two sets S hsmall.1
      (fun i _ j _ => hpairs i j))
  · obtain ⟨d, hdC⟩ := hCne
    apply hminimal.1
    refine ⟨d, ?_⟩
    intro i hi
    cases i with
    | none => exact hdC
    | some i => exact (hkind (hbinary (some i) hi)).elim

end ImpDichotomy.CSP.AlgebraicReductions

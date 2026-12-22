import ImpDichotomy.CSP.StructuralHelly
import ImpDichotomy.CSP.NonlinearMixedFamilies

/-!
# The four-type mixed-family intersection step

This is the final intersection argument in Zhuk Theorem 8.26 for all four
types, with at least one of the two family types nonlinear. A jointly feasible family of one nonabsorbing type and one further
nonlinear set have a common point whenever every pair involving the
further set does. The proof uses actual minimal empty subfamilies; all
nonemptiness premises are explicit.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D I : Type} {r : ℕ}

theorem structural_mixed_family_intersection_nonempty [Fintype D] [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kindB kindC : ReductionKind} (B : I → Set D) (C : Set D)
    (hB : ∀ i, HasStructuralType kindB w (B i)) (hC : HasStructuralType kindC w C)
    (hkind : kindB ≠ .absorbing)
    (hnonlinear : kindB ≠ .linear ∨ kindC ≠ .linear) (hBne : ∃ d, ∀ i, d ∈ B i) (hCne : C.Nonempty)
    (hpair : ∀ i, (B i ∩ C).Nonempty) :
    ∃ d ∈ C, ∀ i, d ∈ B i := by
  classical
  letI : Nonempty D := ⟨hCne.choose⟩
  let sets : Option I → Set D := fun i => i.elim C B
  let kinds : Option I → ReductionKind := fun i => i.elim kindC (fun _ => kindB)
  have htypes : ∀ i, HasStructuralType (kinds i) w (sets i) := by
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
    structural_empty_family_has_classified_obstruction hw hr sets kinds htypes Finset.univ hempty
  rcases hcase with hsmall | hlarge
  · exact hminimal.1 (familyIntersection_nonempty_of_card_le_two sets S hsmall.1
      (fun i _ j _ => hpairs i j))
  · rcases hlarge with hlinear | hbinary
    · rcases hnonlinear with hBlinear | hClinear
      · obtain ⟨d, hdC⟩ := hCne
        apply hminimal.1
        refine ⟨d, ?_⟩
        intro i hi
        cases i with
        | none => exact hdC
        | some i => exact (hBlinear (hlinear (some i) hi)).elim
      · obtain ⟨d, hdB⟩ := hBne
        apply hminimal.1
        refine ⟨d, ?_⟩
        intro i hi
        cases i with
        | none => exact (hClinear (hlinear none hi)).elim
        | some i => exact hdB i
    · obtain ⟨d, hdC⟩ := hCne
      apply hminimal.1
      refine ⟨d, ?_⟩
      intro i hi
      cases i with
      | none => exact hdC
      | some i => exact (hkind (hbinary (some i) hi)).elim

end ImpDichotomy.CSP.AlgebraicReductions

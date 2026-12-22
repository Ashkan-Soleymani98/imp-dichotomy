import ImpDichotomy.CSP.StructuralMixedFamilies

/-! # Pairwise feasibility implies simultaneous feasibility for central and PC sets -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D I : Type} [Fintype D] [Fintype I] [Nonempty D] {r : ℕ}

theorem central_pc_family_nonempty_of_pairwise
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} (habs : kind ≠ .absorbing) (hlin : kind ≠ .linear)
    (B : I → Set D) (hB : ∀ i, HasStructuralType kind w (B i))
    (hpair : ∀ i j, (B i ∩ B j).Nonempty) : ∃ d, ∀ i, d ∈ B i := by
  classical
  by_contra hnone
  have hempty : ¬ (familyIntersection B Finset.univ).Nonempty := by
    simpa only [familyIntersection, Set.mem_setOf_eq, Finset.mem_univ, forall_const] using hnone
  obtain ⟨S, _, hSne, hminimal, hcase⟩ := structural_empty_family_has_classified_obstruction
    hw hr B (fun _ => kind) hB Finset.univ hempty
  rcases hcase with hsmall | hlinear | hbinary
  · exact hminimal.1 (familyIntersection_nonempty_of_card_le_two B S hsmall.1
      (fun i _ j _ => hpair i j))
  · obtain ⟨i, hi⟩ := hSne
    exact hlin (hlinear i hi)
  · obtain ⟨i, hi⟩ := hSne
    exact habs (hbinary i hi)

end ImpDichotomy.CSP.AlgebraicReductions

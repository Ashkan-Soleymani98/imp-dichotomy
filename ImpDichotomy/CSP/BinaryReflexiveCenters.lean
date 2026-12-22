import ImpDichotomy.CSP.CenterFreeRelations
import ImpDichotomy.Algebra.CommonUpperRelations

/-!
# Proper reflexive binary relations produce actual centers

This WNU-specific form of Pinsker math/0211420, Lemma 2.1.36, avoids the
later general order classification. The common-successor relations are
symmetric. With no proper center, their higher powers are forced full;
the resulting common successor is a full-row center of the inverse of the
original relation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem exists_proper_center_of_binary_reflexive
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w)
    {R : Set (Fin 2 → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hdiag : ∀ d : D, ![d, d] ∈ R) (hproper : R ≠ Set.univ)
    (hnondiag : R ≠ coordinateHyperplane 0 1) :
    ∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C := by
  classical
  by_contra hnone
  have hnocenter : NoProperCenter w := by
    intro C hne hC
    by_contra hproperC
    exact hnone ⟨C, hne, hproperC, hC⟩
  have hSrefl := commonUpper_reflexive_of_previous_full (commonUpper_unary_full hdiag)
  have hSclosed := commonUpper_closed hR (Fin 2)
  have hSsym := commonUpper_symmetric R 2
  have hSfull : commonUpper R (Fin 2) = Set.univ := by
    rcases binary_reflexive_symmetric_trivial_of_no_center hw hk hsimple hno hnocenter
        hSclosed hSrefl hSsym with heq | hfull
    · exfalso
      apply hnondiag
      apply Set.Subset.antisymm
      · exact fun a ha => heq ▸ subset_commonUpper_binary hdiag ha
      · intro a ha
        have heqA : ![a 0, a 0] = a := by
          funext q
          fin_cases q
          · rfl
          · exact ha
        exact heqA ▸ hdiag (a 0)
    · exact hfull
  have hfull : ∀ n, 2 ≤ n → commonUpper R (Fin n) = Set.univ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hSfull
    | succ n hn ih =>
      exact reflexive_symmetric_full_of_no_center hw hk hsimple hno hnocenter (by omega)
        (commonUpper_closed hR _) (commonUpper_reflexive_of_previous_full ih)
        (commonUpper_symmetric R _)
  obtain ⟨b, hb⟩ := exists_greatest_of_commonUpper_full
    (hfull (Fintype.card D) Fintype.one_lt_card)
  let invR : Set (Fin 2 → D) := {a | ![a 1, a 0] ∈ R}
  have hinv : IsSubuniverse (powerOperation w) invR := by
    intro a ha
    have hmem := hR (fun i => ![a i 1, a i 0]) ha
    change ![w (fun i => a i 1), w (fun i => a i 0)] ∈ R
    convert hmem using 1
    funext q
    fin_cases q <;> rfl
  have hconstant : ∀ d : D, (fun _ : Fin 2 => d) ∈ invR := fun d => hdiag d
  have hne : (fullRowCenter invR).Nonempty := by
    refine ⟨b, ?_⟩
    intro tail
    exact hb (tail 0)
  have hinvproper : invR ≠ Set.univ := by
    intro hinvfull
    apply hproper
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro a _
    have hmem : ![a 1, a 0] ∈ invR := hinvfull.symm ▸ Set.mem_univ _
    change ![a 0, a 1] ∈ R at hmem
    have heq : ![a 0, a 1] = a := by funext q; fin_cases q <;> rfl
    exact heq ▸ hmem
  have hcenter := full_row_isCenter hw hno invR hinv hconstant hne
  exact (fullRowCenter_ne_univ_of_proper hinvproper) (hnocenter _ hne hcenter)

end ImpDichotomy.CSP.AlgebraicReductions

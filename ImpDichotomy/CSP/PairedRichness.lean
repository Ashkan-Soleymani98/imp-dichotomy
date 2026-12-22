import ImpDichotomy.CSP.PairedIdentifications
import ImpDichotomy.Algebra.FirstCoordinateFork

/-!
# The paired-generated invariant is strongly rich

Pinsker math/0211420, Lemma 2.1.46. Its actual common-first-coordinate
relation has one full equality slice and two constant slices. The proved
single-slice contradiction makes it a power-size relation, hence exactly
the equality hyperplane. This proves deletion injectivity; full deletion
projections then give strong richness by finite cardinality.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem pairedGenerated_stronglyRich_of_normalized_ternary
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hlarge01 : ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ R)
    (hlarge02 : ∀ a : Fin 3 → D, a 0 = a 2 → a ∈ R)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q) :
    StronglyRich (pairedGenerated w) := by
  classical
  have hproj := pairedGenerated_first_projection_full hw hk hsimple hno hnocenter
  have hcover : ∀ a c : D, ∃ d e : D, ![a, c, d, e] ∈ pairedGenerated w := by
    intro a c
    have hmem : ![a, c, c] ∈ (fun b : Fin 4 → D => Fin.init b) '' pairedGenerated w :=
      hproj.symm ▸ Set.mem_univ _
    obtain ⟨b, hb, hba⟩ := hmem
    refine ⟨b 2, b 3, ?_⟩
    have heq : ![a, c, b 2, b 3] = b := by
      funext q
      fin_cases q
      · exact (congrFun hba 0).symm
      · exact (congrFun hba 1).symm
      · rfl
      · rfl
    exact heq.symm ▸ hb
  let T := firstCoordinateFork (pairedGenerated w)
  have hT : (OperationClone.polynomial w).Invariant T := (pairedGenerated_invariant w).firstCoordinateFork
  have hfull01 := firstCoordinateFork_full_slice01 hcover
  have hpair01 := fun a ha h01 => pairedGenerated_pair01_forces23 hw hk hsimple hno hnocenter
    hR hnot hlarge01 hlarge02 hsmall12 (a := a) ha h01
  have hpair23 := fun a ha h23 => pairedGenerated_pair23_forces01 hw hk hsimple hno hnocenter
    hR hnot hlarge01 hlarge02 hsmall12 (a := a) ha h23
  obtain ⟨hsmall02, hsmall12'⟩ := firstCoordinateFork_constant_slices hpair01 hpair23
  have hpower : ∃ s : ℕ, T.ncard = Fintype.card D ^ s := by
    by_contra hbad
    exact false_of_ternary_single_full_slice hw hk hsimple hno hnocenter
      ((polynomial_invariant_iff w T).mp hT).1 ((polynomial_invariant_iff w T).mp hT).2
      hbad hfull01 hsmall02 hsmall12'
  have hproper : T ≠ Set.univ := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne D
    intro hfull
    have hmem : ![x, y, y] ∈ T := hfull.symm ▸ Set.mem_univ _
    exact hxy (hsmall12' _ hmem rfl 0 1)
  have hTeq := eq_hyperplane_of_power_and_full_slice hproper hpower (0 : Fin 3) 1 (by decide) hfull01
  have hinj := firstCoordinateFork_eq_implies_injective_deletion hTeq
  have hdeletions := pairedGenerated_deletion_projection_full hw hk hsimple hno hnocenter
  have hcard : (pairedGenerated w).ncard = Fintype.card D ^ 3 := by
    have himage := Set.ncard_image_of_injOn hinj
    rw [hdeletions 0, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at himage
    exact himage.symm
  exact stronglyRich_of_full_deletions_card hdeletions hcard

end ImpDichotomy.CSP.AlgebraicReductions

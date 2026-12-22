import ImpDichotomy.CSP.ReflexiveCenters
import ImpDichotomy.Algebra.BinaryHomogeneousRelations

/-!
# Symmetric reflexive relations when there is no proper center

The higher-arity case uses the fully proved regular-relation exclusion.
The binary homogeneous case is an actual operation congruence, so simplicity
leaves equality or the full relation. These are consequences of the exact
algebraic definitions, rather than relation-classification assumptions.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

def NoProperCenter (w : (Fin k → D) → D) : Prop :=
  ∀ C : Set D, C.Nonempty → IsCenter w C → C = Set.univ

theorem reflexive_symmetric_full_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {n : ℕ} (hn : 3 ≤ n) {R : Set (Fin n → D)}
    (hR : IsSubuniverse (powerOperation w) R) (hrefl : TotallyReflexive R)
    (hsym : TotallySymmetric R) : R = Set.univ := by
  by_contra hproper
  obtain ⟨C, hne, hproperC, hC⟩ :=
    exists_proper_center_of_reflexive_symmetric hw hk hsimple hno hn hR hrefl hsym hproper
  exact hproperC (hnocenter C hne hC)

theorem reflexive_full_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {n : ℕ} (hn : 3 ≤ n) {R : Set (Fin n → D)}
    (hR : IsSubuniverse (powerOperation w) R) (hrefl : TotallyReflexive R) : R = Set.univ := by
  let clone := OperationClone.polynomial w
  let S := clone.invariantClosure (repeatedTuples D n)
  have hSrefl : TotallyReflexive S := clone.invariantClosure_repeatedTuples_reflexive n
  have hSsym : TotallySymmetric S :=
    clone.invariantClosure_totallySymmetric (repeatedTuples_totallySymmetric D n)
  have hSclosed : IsSubuniverse (powerOperation w) S :=
    (polynomial_invariant_iff w S).mp (clone.invariantClosure_invariant _) |>.1
  have hSfull := reflexive_symmetric_full_of_no_center hw hk hsimple hno hnocenter hn hSclosed hSrefl hSsym
  have hsubset : S ⊆ R := invariantClosure_le (hrefl.polynomial_invariant (by omega) hR) hrefl
  exact Set.Subset.antisymm (Set.subset_univ _) (hSfull ▸ hsubset)

theorem binary_reflexive_symmetric_trivial_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 2 → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R) :
    R = coordinateHyperplane 0 1 ∨ R = Set.univ := by
  classical
  by_cases hproper : R ≠ Set.univ
  · by_cases heq : R = coordinateHyperplane 0 1
    · exact Or.inl heq
    · exfalso
      let clone := OperationClone.polynomial w
      have hinv : clone.Invariant R := hrefl.polynomial_invariant (by decide) hR
      obtain ⟨m, hm, S, hmax⟩ := clone.exists_maximal_reflexive_invariant
        ⟨2, by decide, R, hinv, hrefl, hsym, hproper⟩
      have hclosed : IsSubuniverse (powerOperation w) S :=
        (polynomial_invariant_iff w S).mp hmax.invariant |>.1
      have hm2 : m = 2 := by
        by_contra hne
        have hm3 : 3 ≤ m := by omega
        exact hmax.proper (reflexive_symmetric_full_of_no_center hw hk hsimple hno hnocenter
          hm3 hclosed hmax.reflexive hmax.symmetric)
      subst m
      rcases hmax.commonExtension_eq_or_full with hfixed | hfull
      · have hSdiag := binary_homogeneous_eq_equality hsimple hclosed hmax.reflexive hmax.symmetric
          hfixed hmax.proper
        have hSR : S ⊆ R := by
          rw [hSdiag]
          intro a ha
          apply hrefl
          intro hinj
          exact (by decide : (0 : Fin 2) ≠ 1) (hinj ha)
        have hRS := hmax.maximal R hinv hrefl hsym hSR hproper
        exact heq (hRS.trans hSdiag)
      · have hne := hmax.center_nonempty_of_extension_full hfull
        have hcenter : IsCenter w (fullRowCenter S) :=
          full_row_isCenter hw hno S hclosed (hmax.reflexive.constant_mem (by decide)) hne
        exact (fullRowCenter_ne_univ_of_proper hmax.proper) (hnocenter _ hne hcenter)
  · exact Or.inr (Classical.not_not.mp hproper)

end ImpDichotomy.CSP.AlgebraicReductions

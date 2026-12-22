import ImpDichotomy.CSP.TernaryPatternNormalization
import ImpDichotomy.Algebra.FullSlicePower

/-!
# Antisymmetry in the first two coordinates

Pinsker math/0211420, Lemma 2.1.44. Intersect the normalized relation with
its first-coordinate swap. The intersection has one full equality slice
and two constant slices. If it had non-power size the checked single-slice
contradiction would apply; power size instead makes it exactly that slice.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem ternary_first_pair_antiswap
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hlarge01 : ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ R)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q)
    {a b c : D} (habc : ![a, b, c] ∈ R) (hbac : ![b, a, c] ∈ R) : a = b := by
  classical
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let T := R ∩ reindexRelation R e
  have hT : (OperationClone.polynomial w).Invariant T := hR.inter (hR.reindex e)
  have hlargeT : ∀ row : Fin 3 → D, row 0 = row 1 → row ∈ T := by
    intro row hrow
    refine ⟨hlarge01 row hrow, ?_⟩
    exact reindex_full_slice hlarge01 e row (by simpa [e] using hrow.symm)
  have hsmallT02 : ∀ row ∈ T, row 0 = row 2 → ∀ p q : Fin 3, row p = row q := by
    intro row hrow h02
    exact reindex_constant_slice hsmall12 e row hrow.2 (by simpa [e] using h02)
  have hsmallT12 : ∀ row ∈ T, row 1 = row 2 → ∀ p q : Fin 3, row p = row q :=
    fun row hrow h12 => hsmall12 row hrow.1 h12
  have hpower : ∃ s : ℕ, T.ncard = Fintype.card D ^ s := by
    by_contra hbad
    exact false_of_ternary_single_full_slice hw hk hsimple hno hnocenter
      ((polynomial_invariant_iff w T).mp hT).1 ((polynomial_invariant_iff w T).mp hT).2
      hbad hlargeT hsmallT02 hsmallT12
  have hproper : T ≠ Set.univ := by
    intro hfull
    have hRfull : R = Set.univ := Set.Subset.antisymm (Set.subset_univ _)
      (hfull ▸ (show T ⊆ R from Set.inter_subset_left))
    apply hnot
    refine ⟨3, ?_⟩
    rw [hRfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have heq := eq_hyperplane_of_power_and_full_slice hproper hpower (0 : Fin 3) 1 (by decide) hlargeT
  have hmem : ![a, b, c] ∈ T := by
    refine ⟨habc, ?_⟩
    change (fun i => ![a, b, c] (e i)) ∈ R
    have hvec : (fun i => ![a, b, c] (e i)) = ![b, a, c] := by
      funext i
      fin_cases i <;> simp [e, Equiv.swap_apply_def]
    exact hvec.symm ▸ hbac
  have hout : ![a, b, c] ∈ coordinateHyperplane 0 1 := heq ▸ hmem
  exact hout

end ImpDichotomy.CSP.AlgebraicReductions

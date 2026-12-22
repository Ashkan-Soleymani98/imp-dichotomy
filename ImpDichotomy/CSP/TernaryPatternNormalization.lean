import ImpDichotomy.CSP.TernaryForkReduction
import ImpDichotomy.CSP.TernarySingleFullSlice
import ImpDichotomy.Algebra.RelationReindexing

/-!
# Normalizing the remaining ternary pattern

Pinsker math/0211420, Lemmas 2.1.41--2.1.43. The all-small case is replaced
by the actual fork relation. Coordinate permutations put a full slice in
the first pair. Three full slices imply total reflexivity, and one full
slice was already excluded. The remaining invariant has exactly two full
slices and one constant slice.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

omit [Nontrivial D] in
theorem ternary_reindex_bad
    {w : (Fin k → D) → D} {R : Set (Fin 3 → D)}
    (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) (e : Equiv.Perm (Fin 3)) :
    (OperationClone.polynomial w).Invariant (reindexRelation R e) ∧
      ¬ ∃ s : ℕ, (reindexRelation R e).ncard = Fintype.card D ^ s := by
  refine ⟨hR.reindex e, ?_⟩
  rintro ⟨s, hs⟩
  exact hnot ⟨s, (reindexRelation_ncard R e).symm.trans hs⟩

theorem exists_bad_ternary_full_first_slice
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    ∃ S : Set (Fin 3 → D), (OperationClone.polynomial w).Invariant S ∧
      (¬ ∃ e : ℕ, S.ncard = Fintype.card D ^ e) ∧
      ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ S := by
  classical
  rcases ternary_identification_full_or_constant hw hk hsimple hno hnocenter hR 0 1 (by decide) with h01 | hs01
  · exact ⟨R, hR, hnot, h01⟩
  rcases ternary_identification_full_or_constant hw hk hsimple hno hnocenter hR 0 2 (by decide) with h02 | _
  · let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    obtain ⟨hinv, hbad⟩ := ternary_reindex_bad hR hnot e
    refine ⟨reindexRelation R e, hinv, hbad, ?_⟩
    simpa only [e, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_right] using reindex_full_slice h02 e
  rcases ternary_identification_full_or_constant hw hk hsimple hno hnocenter hR 1 2 (by decide) with h12 | hs12
  · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    obtain ⟨hinv, hbad⟩ := ternary_reindex_bad hR hnot e
    refine ⟨reindexRelation R e, hinv, hbad, ?_⟩
    intro a ha
    exact reindex_full_slice h12 e a (by simpa [e] using ha.symm)
  · obtain ⟨hinv, hbad, h12⟩ := ternary_fork_bad_with_full_slice hw hk hsimple hno hnocenter hR hnot hs01 hs12
    let e : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    obtain ⟨hinv', hbad'⟩ := ternary_reindex_bad hinv hbad e
    refine ⟨reindexRelation (forkRelation R) e, hinv', hbad', ?_⟩
    intro a ha
    exact reindex_full_slice h12 e a (by simpa [e] using ha.symm)

theorem exists_bad_ternary_two_full_slices
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    ∃ S : Set (Fin 3 → D), (OperationClone.polynomial w).Invariant S ∧
      (¬ ∃ e : ℕ, S.ncard = Fintype.card D ^ e) ∧
      (∀ a : Fin 3 → D, a 0 = a 1 → a ∈ S) ∧
      (∀ a : Fin 3 → D, a 0 = a 2 → a ∈ S) ∧
      (∀ a ∈ S, a 1 = a 2 → ∀ p q : Fin 3, a p = a q) := by
  classical
  obtain ⟨S, hS, hbad, h01⟩ := exists_bad_ternary_full_first_slice hw hk hsimple hno hnocenter hR hnot
  rcases ternary_identification_full_or_constant hw hk hsimple hno hnocenter hS 0 2 (by decide) with h02 | hs02
  · rcases ternary_identification_full_or_constant hw hk hsimple hno hnocenter hS 1 2 (by decide) with h12 | hs12
    · exfalso
      have hrefl : TotallyReflexive S := by
        intro a hnon
        by_contra ha
        have hn01 : a 0 ≠ a 1 := fun h => ha (h01 a h)
        have hn02 : a 0 ≠ a 2 := fun h => ha (h02 a h)
        have hn12 : a 1 ≠ a 2 := fun h => ha (h12 a h)
        apply hnon
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      have hfull := reflexive_full_of_no_center hw hk hsimple hno hnocenter (by decide)
        ((polynomial_invariant_iff w S).mp hS).1 hrefl
      apply hbad
      refine ⟨3, ?_⟩
      rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    · exact ⟨S, hS, hbad, h01, h02, hs12⟩
  · rcases ternary_identification_full_or_constant hw hk hsimple hno hnocenter hS 1 2 (by decide) with h12 | hs12
    · let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      obtain ⟨hinv, hbad'⟩ := ternary_reindex_bad hS hbad e
      refine ⟨reindexRelation S e, hinv, hbad', ?_, ?_, ?_⟩
      · intro a ha
        exact reindex_full_slice h01 e a (by simpa [e] using ha.symm)
      · simpa [e] using reindex_full_slice h12 e
      · simpa [e] using reindex_constant_slice hs02 e
    · exact False.elim (false_of_ternary_single_full_slice hw hk hsimple hno hnocenter
        ((polynomial_invariant_iff w S).mp hS).1 ((polynomial_invariant_iff w S).mp hS).2
        hbad h01 hs02 hs12)

end ImpDichotomy.CSP.AlgebraicReductions

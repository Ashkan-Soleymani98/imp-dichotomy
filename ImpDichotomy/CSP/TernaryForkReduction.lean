import ImpDichotomy.CSP.LowArityPowers
import ImpDichotomy.Algebra.ForkCardinality

/-!
# Producing a full equality slice from the all-small ternary case

The auxiliary B′ construction in Pinsker math/0211420 before Lemma 2.1.41.
Two small slices make B′ proper; its full last equality slice and an actual
fork make its size strictly between consecutive powers.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

omit [Fintype D] [Nontrivial D] in
theorem ternary_fork_last_eq_of_first_eq
    {R : Set (Fin 3 → D)}
    (hsmall01 : ∀ a ∈ R, a 0 = a 1 → ∀ p q : Fin 3, a p = a q)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q)
    {a : Fin 3 → D} (ha : a ∈ forkRelation R) (hfirst : a 0 = a 1) : a 1 = a 2 := by
  obtain ⟨x, hx, hy⟩ := ha
  have hleft : ![x, a 0, a 1] ∈ R := by
    convert hx using 1
    funext q
    fin_cases q <;> rfl
  have hright : ![x, a 0, a 2] ∈ R := by
    convert hy using 1
    funext q
    fin_cases q <;> rfl
  have hx0 : x = a 0 := (hsmall12 _ hleft hfirst) 0 1
  have h02 : a 0 = a 2 := (hsmall01 _ hright hx0) 1 2
  exact hfirst.symm.trans h02

omit [Fintype D] in
theorem ternary_fork_proper
    {R : Set (Fin 3 → D)}
    (hsmall01 : ∀ a ∈ R, a 0 = a 1 → ∀ p q : Fin 3, a p = a q)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q) :
    forkRelation R ≠ Set.univ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  intro hfull
  have hmem : ![x, x, y] ∈ forkRelation R := hfull.symm ▸ Set.mem_univ _
  exact hxy (ternary_fork_last_eq_of_first_eq hsmall01 hsmall12 hmem rfl)

theorem ternary_fork_bad_with_full_slice
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hsmall01 : ∀ a ∈ R, a 0 = a 1 → ∀ p q : Fin 3, a p = a q)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q) :
    (OperationClone.polynomial w).Invariant (forkRelation R) ∧
      (¬ ∃ e : ℕ, (forkRelation R).ncard = Fintype.card D ^ e) ∧
      (∀ a : Fin 3 → D, a 1 = a 2 → a ∈ forkRelation R) := by
  have hminimal := polynomial_invariant_card_power_below_three hw hk hsimple hno hnocenter
  have hproj := nonpower_proper_projection_full (OperationClone.polynomial w)
    (polynomial_containsConstants w) hR hnot hminimal
  have htail : ((fun a : Fin 3 → D => Fin.tail a) '' R) = Set.univ :=
    hproj 2 (by decide) (0 : Fin 3).succAbove (Fin.succAbove_right_injective (p := (0 : Fin 3)))
  have hsubset := forkRelation_contains_last_equality htail
  obtain ⟨a, ha, hout⟩ := forkRelation_has_outside_last_equality
    (nonpower_coordinate_fork (OperationClone.polynomial w) hR hnot hminimal (Fin.last 2))
  have hstrict : coordinateHyperplane (D := D) (1 : Fin 3) 2 ⊂ forkRelation R := by
    refine ⟨hsubset, ?_⟩
    intro hback
    exact hout (hback ha)
  have hlower : Fintype.card D ^ 2 < (forkRelation R).ncard := by
    rw [← coordinateHyperplane_ncard (D := D) (n := 2) (1 : Fin 3) 2 (by decide)]
    exact Set.ncard_lt_ncard hstrict
  have hupper : (forkRelation R).ncard < Fintype.card D ^ 3 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Set.ncard_lt_card (ternary_fork_proper hsmall01 hsmall12)
  exact ⟨forkRelation_invariant hR,
    not_card_power_of_strict_interval Fintype.one_lt_card hlower hupper, fun a ha => hsubset ha⟩

end ImpDichotomy.CSP.AlgebraicReductions

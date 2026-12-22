import ImpDichotomy.CSP.TernaryIdentifications
import ImpDichotomy.Algebra.CommonTailRelations

/-!
# A bad ternary invariant cannot have exactly one full equality slice

Pinsker math/0211420, Lemma 2.1.43. Common fixed tails first give a
nontrivial symmetric binary relation, then propagate to the entire carrier.
The two small equality slices contradict the resulting common tail.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem false_of_ternary_single_full_slice
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hconst : ∀ d : D, (fun _ : Fin 3 => d) ∈ R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hlarge : ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ R)
    (hsmall02 : ∀ a ∈ R, a 0 = a 2 → ∀ p q : Fin 3, a p = a q)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q) : False := by
  classical
  have hex : ∃ a ∈ R, a 0 ≠ a 1 := by
    by_contra hnone
    push_neg at hnone
    have heq : R = coordinateHyperplane 0 1 :=
      Set.Subset.antisymm (fun a ha => hnone a ha) (fun a ha => hlarge a ha)
    exact hnot ⟨2, heq ▸ coordinateHyperplane_ncard 0 1 (by decide)⟩
  obtain ⟨a, ha, hdiff⟩ := hex
  have hboard : ![a 0, a 1] ∈ commonTail R (Fin 2) := by
    refine ⟨![a 1, a 2], ?_⟩
    intro x
    fin_cases x
    · have heq : ![a 0, a 1, a 2] = a := by funext q; fin_cases q <;> rfl
      exact heq.symm ▸ ha
    · exact hlarge _ rfl
  have hBfull : commonTail R (Fin 2) = Set.univ := by
    rcases binary_reflexive_symmetric_trivial_of_no_center hw hk hsimple hno hnocenter
        (commonTail_closed hR _) (commonTail_reflexive_of_previous_full (commonTail_unary_full hconst))
        (commonTail_symmetric R 2) with heq | hfull
    · have hmem : ![a 0, a 1] ∈ coordinateHyperplane 0 1 := heq ▸ hboard
      exact False.elim (hdiff hmem)
    · exact hfull
  have hfull : ∀ n, 2 ≤ n → commonTail R (Fin n) = Set.univ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hBfull
    | succ n hn ih =>
      exact reflexive_symmetric_full_of_no_center hw hk hsimple hno hnocenter (by omega)
        (commonTail_closed hR _) (commonTail_reflexive_of_previous_full ih)
        (commonTail_symmetric R _)
  obtain ⟨tail, htail⟩ := exists_commonTail_of_full (hfull (Fintype.card D) Fintype.one_lt_card)
  have hbc : tail 0 = tail 1 := (hsmall02 _ (htail (tail 1)) rfl) 1 2
  obtain ⟨x, hx⟩ := exists_ne (tail 0)
  have hxeq : x = tail 0 := (hsmall12 _ (htail x) hbc) 0 1
  exact hx hxeq

end ImpDichotomy.CSP.AlgebraicReductions

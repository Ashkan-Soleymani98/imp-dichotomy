import ImpDichotomy.CSP.NonpowerTernaryReduction

/-! All polynomial invariants below arity three have power cardinality. -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem polynomial_invariant_card_power_below_three
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w) :
    ∀ n < 3, ∀ R : Set (Fin n → D), (OperationClone.polynomial w).Invariant R →
      ∃ e : ℕ, R.ncard = Fintype.card D ^ e := by
  intro n hn R hR
  by_cases hn2 : n = 2
  · subst n
    exact binary_polynomial_invariant_card_power_of_no_center hw hk hsimple hno hnocenter hR
  · have hn1 : n ≤ 1 := by omega
    letI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn1
    have hdiag := isDiagonal_of_constants_subsingleton
      (hR.constant_mem _ (polynomial_containsConstants w))
    have hirr : Irredundant R := fun i j _ => Subsingleton.elim i j
    have hfull := hirr.eq_univ_of_diagonal hdiag
    refine ⟨n, ?_⟩
    rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end ImpDichotomy.CSP.AlgebraicReductions

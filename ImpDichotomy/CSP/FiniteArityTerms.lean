import ImpDichotomy.CSP.AffineArityPowers
import ImpDichotomy.Algebra.SpecialWeakNearUnanimity
import ImpDichotomy.CSP.HeterogeneousSpecialTerms

/-!
# Actual WNU terms with a prescribed power arity

The complete block power is reindexed to exactly `Fin (k ^ depth)`.
It is a term of the original operation, so it preserves each original
subuniverse, including independently specified reduced domains. No
preservation property of a minimum retraction is used.
-/

namespace ImpDichotomy.Algebra

noncomputable def arityPowerIndexEquiv (k depth : ℕ) :
    WNUIndex k depth ≃ Fin (k ^ depth) :=
  (Fintype.equivFin _).trans (finCongr (wnuIndex_card k depth))

noncomputable def arityPowerTerm (k depth : ℕ) : AlgebraTerm k (Fin (k ^ depth)) :=
  reindexTerm (wnuPowerTerm k depth) (arityPowerIndexEquiv k depth)

theorem arityPowerTerm_eval {D : Type} {k depth : ℕ}
    (w : (Fin k → D) → D) (a : Fin (k ^ depth) → D) :
    (arityPowerTerm k depth).operation w a =
      (wnuPowerTerm k depth).eval w (fun i => a (arityPowerIndexEquiv k depth i)) :=
  eval_reindexTerm w _ _ a

theorem arityPowerTerm_isWeakNearUnanimity {D : Type} {k : ℕ}
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (depth : ℕ) :
    IsWeakNearUnanimity ((arityPowerTerm k depth).operation w) := by
  have heq : (arityPowerTerm k depth).operation w =
      fun a => (wnuPowerTerm k depth).eval w (fun i => a (arityPowerIndexEquiv k depth i)) := by
    funext a
    exact arityPowerTerm_eval w a
  rw [heq]
  exact (wnuPowerTerm_isWeakNearUnanimity hw depth).reindex (arityPowerIndexEquiv k depth)

theorem arityPowerTerm_subuniverse {D : Type} {k : ℕ}
    {w : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse w B) (depth : ℕ) :
    IsSubuniverse ((arityPowerTerm k depth).operation w) B := by
  intro a ha
  exact hB.term_mem (arityPowerTerm k depth) a ha

theorem arityPowerTerm_three_le {k : ℕ} (hk : 3 ≤ k) (M : ℕ) :
    3 ≤ k ^ M.factorial := by
  calc
    3 ≤ k := hk
    _ = k ^ 1 := (pow_one k).symm
    _ ≤ k ^ M.factorial := Nat.pow_le_pow_right (by omega) (Nat.factorial_pos M)

end ImpDichotomy.Algebra

namespace ImpDichotomy.CSP.Relations

open Algebra

theorem arityPowerTerm_table {I : Type} {A : I → Type} {k : ℕ}
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R) (depth : ℕ) :
    IsSubuniverse (productOperation (fun i => (arityPowerTerm k depth).operation (w i))) R :=
  product_table_closed_under_term w hR (arityPowerTerm k depth)

end ImpDichotomy.CSP.Relations

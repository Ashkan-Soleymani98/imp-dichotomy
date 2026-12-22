import ImpDichotomy.Algebra.SpecialWeakNearUnanimity

/-!
# Special term normalization also for binary WNU operations

Doubling the uniform idempotent iterate preserves the pointed maps and
ensures at least four term leaves even from a binary WNU.  Thus the actual
special-term normalization used in the bridge proof needs only arity two.
The original operation and its compatible relations are retained.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {m : ℕ}

theorem weakNearUnanimity_exists_special_term_two [Fintype D]
    (hm : 2 ≤ m) {w : (Fin m → D) → D} (hw : IsWeakNearUnanimity w) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ term : AlgebraTerm m (Fin r),
      IsSpecialWeakNearUnanimity (term.operation w) := by
  classical
  obtain ⟨N, hN, hidem⟩ := exists_uniform_idempotent_iterate (D := D)
  let i₀ : Fin m := ⟨0, by omega⟩
  let e : WNUIndex m (N + N) ≃ Fin (Fintype.card (WNUIndex m (N + N))) := Fintype.equivFin _
  have hIter (f : D → D) : f^[N + N] = f^[N] := by
    funext x
    rw [Function.iterate_add_apply]
    exact hidem f x
  have hspecial : IsSpecialWeakNearUnanimity
      (fun a => (wnuPowerTerm m (N + N)).eval w a) := by
    refine ⟨wnuPowerTerm_isWeakNearUnanimity hw (N + N), ?_⟩
    intro i x y
    simp only [wnuPowerTerm_pointed hw i₀, hIter]
    exact hidem (pointed w i₀ x) y
  refine ⟨Fintype.card (WNUIndex m (N + N)), ?_, reindexTerm (wnuPowerTerm m (N + N)) e, ?_⟩
  · rw [wnuIndex_card]
    have hfour : 4 ≤ m ^ (N + N) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
        _ ≤ m ^ (N + N) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have heval : (reindexTerm (wnuPowerTerm m (N + N)) e).operation w =
        fun a => (wnuPowerTerm m (N + N)).eval w (fun i => a (e i)) := by
      funext a
      exact eval_reindexTerm w (wnuPowerTerm m (N + N)) e a
    rw [heval]
    exact IsSpecialWeakNearUnanimity.reindex (I := WNUIndex m (N + N))
      (J := Fin (Fintype.card (WNUIndex m (N + N)))) hspecial e

end ImpDichotomy.CSP.Relations

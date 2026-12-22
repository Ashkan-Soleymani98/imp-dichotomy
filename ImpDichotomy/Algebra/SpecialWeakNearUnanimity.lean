import ImpDichotomy.Algebra.WeakNearUnanimity
import ImpDichotomy.Algebra.FiniteFunctionIterates

/-!
# Normalizing a weak near-unanimity operation

Disjoint block powers preserve weak near-unanimity. Their pointed unary maps
are iterates of the original pointed map. A common idempotent iterate on a
finite carrier therefore yields a special WNU term, as required at the start
of Zhuk's algorithm. The construction uses actual terms of the given operation.
-/

namespace ImpDichotomy.Algebra

variable {D I J : Type} {k : ℕ}

theorem pointed_reindex [DecidableEq I] [DecidableEq J]
    (t : (I → D) → D) (e : I ≃ J) (j : J) (x y : D) :
    pointed (fun a : J → D => t (fun i => a (e i))) j x y =
      pointed t (e.symm j) x y := by
  unfold pointed
  change t (fun i => oneException x y j (e i)) = t (oneException x y (e.symm j))
  apply congrArg t
  funext i
  simp only [oneException, e.eq_symm_apply]

theorem IsSpecialWeakNearUnanimity.reindex [DecidableEq I] [DecidableEq J]
    {t : (I → D) → D} (ht : IsSpecialWeakNearUnanimity t) (e : I ≃ J) :
    IsSpecialWeakNearUnanimity (fun a : J → D => t (fun i => a (e i))) := by
  refine ⟨ht.1.reindex e, ?_⟩
  intro i x y
  simpa only [pointed_reindex] using ht.2 (e.symm i) x y

theorem pointed_blockTerm [DecidableEq I] [DecidableEq J]
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (outer : AlgebraTerm k I) (inner : AlgebraTerm k J)
    (i : I) (j : J) (x y : D) :
    pointed (fun a => (blockTerm outer inner).eval t a) (i, j) x y =
      pointed (fun a => outer.eval t a) i x
        (pointed (fun a => inner.eval t a) j x y) := by
  unfold pointed
  change (blockTerm outer inner).eval t (oneException x y (i, j)) =
    outer.eval t (oneException x (inner.eval t (oneException x y j)) i)
  rw [eval_blockTerm]
  congr 1
  funext q
  by_cases hq : q = i
  · subst q
    simp only [oneException, Prod.mk.injEq, true_and, ite_true]
    rfl
  · have hrow : (fun r => oneException x y (i, j) (q, r)) = fun _ => x := by
      funext r
      simp [oneException, hq]
    rw [hrow, inner.eval_constant ht]
    simp [oneException, hq]

theorem weakNearUnanimity_blockTerm [DecidableEq I] [DecidableEq J]
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (outer : AlgebraTerm k I) (inner : AlgebraTerm k J)
    (ho : IsWeakNearUnanimity (fun a => outer.eval t a))
    (hi : IsWeakNearUnanimity (fun a => inner.eval t a)) :
    IsWeakNearUnanimity (fun a => (blockTerm outer inner).eval t a) := by
  refine ⟨fun x => (blockTerm outer inner).eval_constant ht x, ?_⟩
  intro x y i j
  change pointed (fun a => (blockTerm outer inner).eval t a) i x y =
    pointed (fun a => (blockTerm outer inner).eval t a) j x y
  rw [pointed_blockTerm ht outer inner i.1 i.2,
    pointed_blockTerm ht outer inner j.1 j.2]
  have hinner : pointed (fun a => inner.eval t a) i.2 x y =
      pointed (fun a => inner.eval t a) j.2 x y := hi.2 x y _ _
  rw [hinner]
  exact ho.2 x _ _ _

/-- Leaf positions in the complete depth-`n` block term. -/
def WNUIndex (m : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin m × WNUIndex m n

instance wnuIndexFintype (m : ℕ) : (n : ℕ) → Fintype (WNUIndex m n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
      letI := wnuIndexFintype m n
      exact inferInstanceAs (Fintype (Fin m × WNUIndex m n))

instance wnuIndexDecidableEq (m : ℕ) : (n : ℕ) → DecidableEq (WNUIndex m n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => @instDecidableEqProd (Fin m) (WNUIndex m n) inferInstance
      (wnuIndexDecidableEq m n)

def wnuPowerTerm (m : ℕ) : (n : ℕ) → AlgebraTerm m (WNUIndex m n)
  | 0 => AlgebraTerm.var PUnit.unit
  | n + 1 => blockTerm (AlgebraTerm.node AlgebraTerm.var) (wnuPowerTerm m n)

theorem wnuPowerTerm_isWeakNearUnanimity {m : ℕ} {t : (Fin m → D) → D}
    (ht : IsWeakNearUnanimity t) (n : ℕ) :
    IsWeakNearUnanimity (fun a => (wnuPowerTerm m n).eval t a) := by
  induction n with
  | zero =>
      refine ⟨fun _ => rfl, ?_⟩
      intro x y i j
      rfl
  | succ n ih =>
      exact weakNearUnanimity_blockTerm ht.1 _ _ ht ih

theorem wnuPowerTerm_pointed {m : ℕ} {t : (Fin m → D) → D}
    (ht : IsWeakNearUnanimity t) (i₀ : Fin m) (n : ℕ)
    (i : WNUIndex m n) (x y : D) :
    pointed (fun a => (wnuPowerTerm m n).eval t a) i x y =
      (pointed t i₀ x)^[n] y := by
  induction n with
  | zero => cases i; rfl
  | succ n ih =>
      change pointed (fun a => (blockTerm (AlgebraTerm.node AlgebraTerm.var)
        (wnuPowerTerm m n)).eval t a) (i.1, i.2) x y = _
      rw [pointed_blockTerm ht.1, ih]
      change pointed t i.1 x ((pointed t i₀ x)^[n] y) = _
      rw [show pointed t i.1 x ((pointed t i₀ x)^[n] y) =
        pointed t i₀ x ((pointed t i₀ x)^[n] y) from ht.2 x _ _ _]
      exact (Function.iterate_succ_apply' _ _ _).symm

theorem wnuIndex_card (m n : ℕ) : Fintype.card (WNUIndex m n) = m ^ n := by
  induction n with
  | zero => simp [WNUIndex]
  | succ n ih => simp [WNUIndex, Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

/-- Special WNU existence with the required arity and an actual preserving
term operation. The normalization does not assume a special-WNU theorem. -/
theorem weakNearUnanimity_exists_special_term [Fintype D] {m : ℕ}
    (hm : 3 ≤ m) {t : (Fin m → D) → D} (ht : IsWeakNearUnanimity t) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ term : AlgebraTerm m (Fin r),
      IsSpecialWeakNearUnanimity (term.operation t) := by
  classical
  obtain ⟨N, hN, hidem⟩ := exists_uniform_idempotent_iterate (D := D)
  let i₀ : Fin m := ⟨0, by omega⟩
  let e : WNUIndex m N ≃ Fin (Fintype.card (WNUIndex m N)) := Fintype.equivFin _
  have hWNU := wnuPowerTerm_isWeakNearUnanimity ht N
  have hspecial : IsSpecialWeakNearUnanimity
      (fun a => (wnuPowerTerm m N).eval t a) := by
    refine ⟨hWNU, ?_⟩
    intro i x y
    simp only [wnuPowerTerm_pointed ht i₀]
    exact hidem (pointed t i₀ x) y
  refine ⟨Fintype.card (WNUIndex m N), ?_, reindexTerm (wnuPowerTerm m N) e, ?_⟩
  · rw [wnuIndex_card]
    have hpow : m ≤ m ^ N := by
      calc
        m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ N := Nat.pow_le_pow_right (by omega) hN
    exact hm.trans hpow
  · have heval : (reindexTerm (wnuPowerTerm m N) e).operation t =
        fun a => (wnuPowerTerm m N).eval t (fun i => a (e i)) := by
      funext a
      exact eval_reindexTerm t (wnuPowerTerm m N) e a
    rw [heval]
    exact IsSpecialWeakNearUnanimity.reindex (I := WNUIndex m N)
      (J := Fin (Fintype.card (WNUIndex m N))) hspecial e

def HasSpecialWeakNearUnanimity (Γ : Language D) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ t : (Fin m → D) → D,
    Preserves Γ t ∧ IsSpecialWeakNearUnanimity t

theorem hasTaylor_hasSpecialWeakNearUnanimity [Fintype D]
    (Γ : Language D) (hΓ : HasTaylor Γ) : HasSpecialWeakNearUnanimity Γ := by
  obtain ⟨m, hm, t, hpres, hWNU⟩ := hasTaylor_hasWeakNearUnanimity Γ hΓ
  obtain ⟨r, hr, term, hspecial⟩ := weakNearUnanimity_exists_special_term hm hWNU
  exact ⟨r, hr, term.operation t, term.operation_preserves hpres, hspecial⟩

end ImpDichotomy.Algebra

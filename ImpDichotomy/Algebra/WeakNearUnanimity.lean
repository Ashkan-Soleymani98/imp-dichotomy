import ImpDichotomy.Algebra.TaylorCyclic

/-!
# Weak near-unanimity operations

The definition includes idempotence. Arity at least three is required by the
language-existence predicate. The proved prime cyclic-term theorem supplies
these operations from the actual Taylor hypothesis, as required by the
algebraic starting point of Zhuk's CSP algorithm.
-/

namespace ImpDichotomy.Algebra

open Reconstruction

variable {D I J : Type}

def oneException [DecidableEq I] (x y : D) (i : I) : I → D :=
  fun j => if j = i then y else x

def IsWeakNearUnanimity [DecidableEq I] (t : (I → D) → D) : Prop :=
  (∀ x : D, t (fun _ => x) = x) ∧
    ∀ (x y : D) (i j : I), t (oneException x y i) = t (oneException x y j)

theorem IsWeakNearUnanimity.reindex [DecidableEq I] [DecidableEq J]
    {t : (I → D) → D} (ht : IsWeakNearUnanimity t) (e : I ≃ J) :
    IsWeakNearUnanimity (fun a : J → D => t (fun i => a (e i))) := by
  refine ⟨ht.1, ?_⟩
  intro x y i j
  have hinput (r : J) : (fun q : I => oneException x y r (e q)) =
      oneException x y (e.symm r) := by
    funext q
    simp only [oneException, e.eq_symm_apply]
  change t (fun q => oneException x y i (e q)) = t (fun q => oneException x y j (e q))
  rw [hinput i, hinput j]
  exact ht.2 x y _ _

theorem translationCyclic_isWeakNearUnanimity {p : ℕ} [NeZero p]
    {t : (ZMod p → D) → D} (hidem : ∀ x : D, t (fun _ => x) = x)
    (hcyclic : IsTranslationCyclic t) : IsWeakNearUnanimity t := by
  refine ⟨hidem, ?_⟩
  intro x y i j
  have hshift : (fun r : ZMod p => oneException x y i (r + (i - j))) =
      oneException x y j := by
    funext r
    have heq : r + (i - j) = i ↔ r = j := by
      constructor
      · intro h
        apply sub_eq_zero.mp
        calc
          r - j = (r + (i - j)) - i := by abel
          _ = i - i := by rw [h]
          _ = 0 := sub_self i
      · intro h; subst r; abel
    simp only [oneException, heq]
  have h := hcyclic (i - j) (oneException x y i)
  rw [hshift] at h
  exact h.symm

theorem finCyclic_isWeakNearUnanimity {p : ℕ} [NeZero p]
    {t : (Fin p → D) → D} (hidem : IsIdempotent t) (hcyclic : IsFinCyclic t) :
    IsWeakNearUnanimity t := by
  have h := translationCyclic_isWeakNearUnanimity (t := zmodOperation t)
    (zmodOperation_idempotent t hidem) (zmodOperation_isTranslationCyclic t hcyclic)
  have h' := IsWeakNearUnanimity.reindex (I := ZMod p) (J := Fin p) h
    (ZMod.finEquiv p).symm
  convert h' using 1
  funext a
  congr 1
  funext i
  exact congrArg a ((ZMod.finEquiv p).symm_apply_apply i).symm

theorem IsWeakNearUnanimity.isTaylor {m : ℕ} {t : (Fin m → D) → D}
    (ht : IsWeakNearUnanimity t) (hm : 2 ≤ m) : IsTaylor t := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  refine ⟨ht.1, ?_⟩
  intro i
  obtain ⟨j, hji⟩ := exists_ne i
  refine ⟨(fun q => decide (q = j)), (fun q => decide (q = i)), ?_, by simp, ?_⟩
  · simp [Ne.symm hji]
  · intro x y
    simpa only [oneException, decide_eq_true_eq] using ht.2 x y j i

def HasWeakNearUnanimity (Γ : Language D) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ t : (Fin m → D) → D, Preserves Γ t ∧ IsWeakNearUnanimity t

theorem hasTaylor_hasWeakNearUnanimity [Fintype D] (Γ : Language D) (hΓ : HasTaylor Γ) :
    HasWeakNearUnanimity Γ := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (Fintype.card D + 3)
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨t, ht, hidem, hcyclic⟩ :=
    hasTaylor_exists_prime_cyclic_polymorphism Γ hΓ hp (by omega)
  exact ⟨p, by omega, t, ht, finCyclic_isWeakNearUnanimity hidem hcyclic⟩

theorem hasWeakNearUnanimity_hasTaylor (Γ : Language D) (hΓ : HasWeakNearUnanimity Γ) :
    HasTaylor Γ := by
  obtain ⟨m, hm, t, ht, hWNU⟩ := hΓ
  exact ⟨m, by omega, t, ht, hWNU.isTaylor (by omega)⟩

theorem hasTaylor_iff_hasWeakNearUnanimity [Fintype D] (Γ : Language D) :
    HasTaylor Γ ↔ HasWeakNearUnanimity Γ :=
  ⟨hasTaylor_hasWeakNearUnanimity Γ, hasWeakNearUnanimity_hasTaylor Γ⟩

/-- The pointed binary operation used to define a special WNU. -/
def pointed [DecidableEq I] (t : (I → D) → D) (i : I) (x y : D) : D :=
  t (oneException x y i)

def IsSpecialWeakNearUnanimity [DecidableEq I] (t : (I → D) → D) : Prop :=
  IsWeakNearUnanimity t ∧ ∀ (i : I) (x y : D), pointed t i x (pointed t i x y) = pointed t i x y

end ImpDichotomy.Algebra

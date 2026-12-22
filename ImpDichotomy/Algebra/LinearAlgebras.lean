import ImpDichotomy.Algebra.WNUTransport
import Mathlib.Data.ZMod.Basic

/-!
# Linear algebras

This is the explicit isomorphism definition of Zhuk, arXiv:1704.01914v11,
Section 3.3: a finite product of prime fields, with the basic operation the
sum of its inputs. Idempotence yields the one-exception identity of Lemma
7.23. No classification of subalgebras or CSP algorithm is assumed.
-/

namespace ImpDichotomy.Algebra

variable {D : Type} {k : ℕ}

structure LinearWitness (w : (Fin k → D) → D) where
  dimension : ℕ
  prime : Fin dimension → ℕ
  isPrime : ∀ j, (prime j).Prime
  equiv : D ≃ ∀ j, ZMod (prime j)
  map_operation : ∀ a : Fin k → D,
    equiv (w a) = fun j => ∑ i : Fin k, equiv (a i) j

def IsLinear (w : (Fin k → D) → D) : Prop :=
  IsIdempotent w ∧ Nonempty (LinearWitness w)

theorem sum_oneException_of_sum_constant {G : Type} [AddCommGroup G]
    (i : Fin k) (x y : G) (hconstant : (∑ _j : Fin k, x) = x) :
    (∑ j : Fin k, oneException x y i j) = y := by
  have hargs : oneException x y i =
      fun j => x + if j = i then y - x else 0 := by
    funext j
    by_cases hj : j = i
    · simp only [oneException, if_pos hj]
      abel
    · simp only [oneException, if_neg hj, add_zero]
  rw [hargs, Finset.sum_add_distrib, hconstant]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  abel

/-- In a linear idempotent algebra the exceptional input is returned. -/
theorem LinearWitness.pointed_eq {w : (Fin k → D) → D}
    (h : LinearWitness w) (hid : IsIdempotent w) (i : Fin k) (x y : D) :
    pointed w i x y = y := by
  apply h.equiv.injective
  funext j
  have hconstant : (∑ _i : Fin k, h.equiv x j) = h.equiv x j := by
    have hc := congrFun (h.map_operation (fun _ => x)) j
    rw [hid] at hc
    exact hc.symm
  change h.equiv (w (oneException x y i)) j = h.equiv y j
  rw [h.map_operation]
  have hargs : (fun q => h.equiv (oneException x y i q) j) =
      oneException (h.equiv x j) (h.equiv y j) i := by
    funext q
    by_cases hqi : q = i <;> simp only [oneException, hqi, if_true, if_false]
  change (∑ q : Fin k, (fun q => h.equiv (oneException x y i q) j) q) = _
  rw [hargs]
  exact sum_oneException_of_sum_constant i _ _ hconstant

theorem IsLinear.pointed_eq {w : (Fin k → D) → D}
    (h : IsLinear w) (i : Fin k) (x y : D) : pointed w i x y = y := by
  obtain ⟨hid, ⟨witness⟩⟩ := h
  exact witness.pointed_eq hid i x y

theorem IsLinear.isSpecialWeakNearUnanimity {w : (Fin k → D) → D}
    (h : IsLinear w) : IsSpecialWeakNearUnanimity w := by
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro x y i j
    exact (h.pointed_eq i x y).trans (h.pointed_eq j x y).symm
  · intro i x y
    rw [h.pointed_eq]

end ImpDichotomy.Algebra

import ImpDichotomy.Algebra.AffineWeakNearUnanimity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Arity powers on actual finite affine WNU blocks

For an additive representation of a WNU operation, all coordinate
endomorphisms coincide and multiplication by the arity is their left
inverse. Hence scalar multiplication by the arity is a permutation of
the finite group. Euler's theorem then gives a uniform power of the
arity congruent to one modulo every element order. This is the finite
group calculation used in the original-block lifting argument of
Zhuk, arXiv:1501.04597v2, Lemma 9.6. It requires neither a prime-field
group nor specialness of a retracted operation.
-/

namespace ImpDichotomy.Algebra

variable {G : Type} [AddCommGroup G] {k : ℕ}

def arityScalarHom (k : ℕ) : G →+ G where
  toFun := fun x => k • x
  map_zero' := nsmul_zero k
  map_add' := fun x y => nsmul_add x y k

theorem AdditiveOperationRepresentation.arity_nsmul_coefficient
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsWeakNearUnanimity w) (i : Fin k) (x : G) :
    k • h.coefficient i x = x := by
  have heq := h.eval_eq (fun _ => x)
  rw [hw.1 x] at heq
  have hcoeff : (fun j : Fin k => h.coefficient j x) =
      fun _ => h.coefficient i x := by
    funext j
    rw [h.coefficient_eq hw j i]
  change x = ∑ j : Fin k, (fun j => h.coefficient j x) j at heq
  rw [hcoeff] at heq
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using heq.symm

theorem AdditiveOperationRepresentation.arityScalar_bijective [Finite G]
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsWeakNearUnanimity w) (hk : 0 < k) :
    Function.Bijective (arityScalarHom (G := G) k) := by
  have hsurj : Function.Surjective (arityScalarHom (G := G) k) := by
    intro x
    exact ⟨h.coefficient ⟨0, hk⟩ x, h.arity_nsmul_coefficient hw ⟨0, hk⟩ x⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

theorem coprime_addOrderOf_of_arityScalar_injective [Finite G]
    (hinj : Function.Injective (arityScalarHom (G := G) k)) (x : G) :
    Nat.Coprime k (addOrderOf x) := by
  have horder := addOrderOf_injective (arityScalarHom (G := G) k) hinj x
  change addOrderOf (k • x) = addOrderOf x at horder
  rw [addOrderOf_nsmul] at horder
  have hn := addOrderOf_pos x
  have hpos := Nat.gcd_pos_of_pos_left k hn
  have hnot : ¬1 < (addOrderOf x).gcd k := by
    intro hgt
    have hlt := Nat.div_lt_self hn hgt
    omega
  have hgcd : (addOrderOf x).gcd k = 1 := by omega
  exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm

theorem arity_power_factorial_nsmul_sub_one [Finite G]
    (hinj : Function.Injective (arityScalarHom (G := G) k)) (hk : 0 < k)
    (M : ℕ) (hM : Nat.card G ≤ M) (x : G) :
    (k ^ M.factorial - 1) • x = 0 := by
  have hn := addOrderOf_pos x
  have hcoprime := coprime_addOrderOf_of_arityScalar_injective hinj x
  have hφpos : 0 < (addOrderOf x).totient := Nat.totient_pos.mpr hn
  have hφle : (addOrderOf x).totient ≤ M :=
    (Nat.totient_le _).trans (addOrderOf_le_card.trans hM)
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hφpos hφle
  have hpow : k ^ M.factorial ≡ 1 [MOD addOrderOf x] := by
    have heuler := (Nat.ModEq.pow_totient hcoprime).pow r
    rw [← pow_mul, ← hr, one_pow] at heuler
    exact heuler
  have hle : 1 ≤ k ^ M.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos hk))
  have hdvd : addOrderOf x ∣ k ^ M.factorial - 1 :=
    (Nat.modEq_iff_dvd' hle).mp hpow.symm
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

theorem AdditiveOperationRepresentation.arity_power_factorial_nsmul_sub_one [Finite G]
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsWeakNearUnanimity w) (hk : 0 < k)
    (M : ℕ) (hM : Nat.card G ≤ M) (x : G) :
    (k ^ M.factorial - 1) • x = 0 :=
  ImpDichotomy.Algebra.arity_power_factorial_nsmul_sub_one
    (h.arityScalar_bijective hw hk).1 hk M hM x

end ImpDichotomy.Algebra

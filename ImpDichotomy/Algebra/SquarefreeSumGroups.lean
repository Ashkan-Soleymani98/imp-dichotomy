import ImpDichotomy.Algebra.LinearHomomorphicImages
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Finite groups killed by a squarefree integer are products of prime fields

The finite abelian group structure theorem supplies actual cyclic
prime-power factors. The squarefree annihilator forces every nontrivial
factor exponent to be one. Trivial factors are removed explicitly and the
remaining finite index type is numbered by `Fin`.
-/

namespace ImpDichotomy.Algebra

variable {G : Type} [AddCommGroup G] [Finite G]

private noncomputable def removeZeroPowers {I : Type} [Fintype I]
    (p e : I → ℕ) :
    (∀ i, ZMod (p i ^ e i)) ≃+ (∀ i : {i : I // e i ≠ 0}, ZMod (p i.val ^ e i.val)) := by
  classical
  exact {
    toFun := fun x i => x i.val
    invFun := fun x i => if h : e i = 0 then 0 else x ⟨i, h⟩
    left_inv := by
      intro x
      funext i
      dsimp only
      by_cases h : e i = 0
      · rw [dif_pos h]
        letI : Subsingleton (ZMod (p i ^ e i)) := ZMod.subsingleton_iff.mpr (by simp [h])
        exact Subsingleton.elim _ _
      · rw [dif_neg h]
    right_inv := by
      intro x
      funext i
      exact dif_neg i.property
    map_add' := fun _ _ => rfl
  }

theorem exists_prime_product_equiv_of_squarefree_annihilator (N : ℕ) (hN : Squarefree N)
    (hkill : ∀ x : G, N • x = 0) :
    ∃ (n : ℕ) (p : Fin n → ℕ), (∀ i, (p i).Prime) ∧ Nonempty (G ≃+ ∀ i, ZMod (p i)) := by
  classical
  obtain ⟨I, hI, p, hp, e, ⟨g⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  letI : Fintype I := hI
  let g' := g.trans (DirectSum.addEquivProd (fun i => ZMod (p i ^ e i)))
  have hexponent (i : I) : e i = 0 ∨ e i = 1 := by
    let a : ∀ j, ZMod (p j ^ e j) := Function.update (fun _ => 0) i 1
    have hz := congrFun (congrArg g' (hkill (g'.symm a))) i
    have hone : N • (1 : ZMod (p i ^ e i)) = 0 := by
      simpa only [map_nsmul, AddEquiv.apply_symm_apply, map_zero, Pi.smul_apply,
        a, Function.update_self, Pi.zero_apply] using hz
    have hdvd : p i ^ e i ∣ N := by
      rw [← ZMod.addOrderOf_one (p i ^ e i)]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hone
    have hsq : Squarefree (p i ^ e i) := hN.squarefree_of_dvd hdvd
    apply hsq.eq_zero_or_one_of_pow_of_not_isUnit
    simpa only [Nat.isUnit_iff] using (hp i).ne_one
  let J := {i : I // e i ≠ 0}
  let g'' := g'.trans (removeZeroPowers p e)
  have hone (i : J) : e i.val = 1 := (hexponent i.val).resolve_left i.property
  let primeFactors : (∀ i : J, ZMod (p i.val ^ e i.val)) ≃+ (∀ i : J, ZMod (p i.val)) :=
    AddEquiv.piCongrRight (fun i => (ZMod.ringEquivCongr (by rw [hone i, pow_one])).toAddEquiv)
  let code : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let reindex : (∀ i : J, ZMod (p i.val)) ≃+
      (∀ j : Fin (Fintype.card J), ZMod (p (code.symm j).val)) := {
    Equiv.piCongrLeft' (fun i : J => ZMod (p i.val)) code with
    map_add' := fun _ _ => rfl
  }
  exact ⟨Fintype.card J, fun j => p (code.symm j).val, fun j => hp _,
    ⟨((g''.trans primeFactors).trans reindex)⟩⟩

theorem squarefree_prime_finset_product (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hpS q hqS hpq
    apply Nat.coprime_iff_isRelPrime.mp
    apply (hp p hpS).coprime_iff_not_dvd.mpr
    intro hdvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq (hp p hpS) (hp q hqS)).mp hdvd)
  · exact fun p hpS => (hp p hpS).squarefree

end ImpDichotomy.Algebra

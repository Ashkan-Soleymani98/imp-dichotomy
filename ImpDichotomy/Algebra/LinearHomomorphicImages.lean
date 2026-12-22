import ImpDichotomy.Algebra.AdditivePolynomialObstruction
import ImpDichotomy.Algebra.HomomorphismKernels
import ImpDichotomy.Algebra.LinearAbsorption
import ImpDichotomy.CSP.FiniteSumCosets
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual additive quotients of finite sum algebras

The equality kernel of an onto sum-algebra homomorphism is a coset relation
containing zero and the diagonal. It is therefore given by an actual
additive subgroup of differences. Its ordinary additive quotient is
isomorphic to the target as an algebra. This proves that a nontrivial
homomorphic image of a linear algebra cannot be polynomially complete,
without presupposing a product-of-prime-fields representation of the image.
-/

namespace ImpDichotomy.Algebra

variable {G E D : Type} {r : ℕ}

theorem OperationHom.exists_sum_kernel_subgroup [AddCommGroup G] [Finite G]
    {w : (Fin r → E) → E} (f : OperationHom (sumOperation (G := G)) w) (hr : 2 ≤ r) :
    ∃ H : AddSubgroup G, ∀ x y, f x = f y ↔ x - y ∈ H := by
  let R : Set (G × G) := {pair | f pair.1 = f pair.2}
  have hR : IsSubuniverse (sumOperation (G := G × G) (k := r)) R := by
    intro a ha
    change f ((∑ i, a i).1) = f ((∑ i, a i).2)
    rw [Prod.fst_sum, Prod.snd_sum]
    change f (sumOperation (fun i => (a i).1)) = f (sumOperation (fun i => (a i).2))
    rw [f.map_operation, f.map_operation]
    exact congrArg w (funext ha)
  obtain ⟨K, hK⟩ := CSP.PrimeAffine.exists_coset_at_of_sum_closed hr hR (0, 0) rfl
  have hkernel (x y : G) : (x, y) ∈ K ↔ f x = f y := by
    simpa only [Prod.mk_zero_zero, sub_zero, R, Set.mem_setOf_eq] using (hK (x, y)).symm
  let axis : G →+ G × G := {
    toFun := fun x => (x, 0)
    map_zero' := rfl
    map_add' := fun _ _ => by simp
  }
  let H := K.comap axis
  refine ⟨H, ?_⟩
  intro x y
  have hdiag : (y, y) ∈ K := (hkernel y y).mpr rfl
  constructor
  · intro hxy
    have h := K.sub_mem ((hkernel x y).mpr hxy) hdiag
    change (x - y, 0) ∈ K
    simpa using h
  · intro hxy
    change (x - y, 0) ∈ K at hxy
    have h := K.add_mem hxy hdiag
    exact (hkernel x y).mp (by simpa using h)

theorem OperationHom.exists_additive_quotient [AddCommGroup G] [Finite G]
    {w : (Fin r → E) → E} (f : OperationHom (sumOperation (G := G)) w)
    (hsurj : Function.Surjective f) (hr : 2 ≤ r) :
    ∃ (H : AddSubgroup G) (g : OperationHom (sumOperation (G := G ⧸ H)) w),
      Function.Bijective g := by
  classical
  obtain ⟨H, hH⟩ := f.exists_sum_kernel_subgroup hr
  let g : G ⧸ H → E := Quotient.lift f (by
    intro x y hxy
    apply (hH x y).mpr
    have h : -x + y ∈ H := (QuotientAddGroup.leftRel_apply).mp hxy
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using H.neg_mem h)
  have hg (x : G) : g (QuotientAddGroup.mk' H x) = f x := rfl
  have hinj : Function.Injective g := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    apply Quotient.sound
    apply (QuotientAddGroup.leftRel_apply).mpr
    have h : x - y ∈ H := (hH x y).mp hxy
    convert H.neg_mem h using 1 <;> abel
  have honto : Function.Surjective g := by
    intro b
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨QuotientAddGroup.mk' H a, ha⟩
  refine ⟨H, ⟨g, ?_⟩, hinj, honto⟩
  intro a
  choose source hsource using (fun i => QuotientAddGroup.mk'_surjective H (a i))
  have hsum : QuotientAddGroup.mk' H (∑ i, source i) = ∑ i, a i := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hsource i)
  change g (∑ i, a i) = w (fun i => g (a i))
  rw [← hsum, hg]
  change f (sumOperation source) = _
  rw [f.map_operation]
  apply congrArg w
  funext i
  exact (hg (source i)).symm.trans (congrArg g (hsource i))

theorem OperationHom.not_polynomiallyComplete_sum_image [AddCommGroup G] [Finite G]
    [Nontrivial E] {w : (Fin r → E) → E}
    (f : OperationHom (sumOperation (G := G)) w) (hsurj : Function.Surjective f)
    (hr : 2 ≤ r) : ¬PolynomiallyComplete w := by
  obtain ⟨H, g, hbij⟩ := f.exists_additive_quotient hsurj hr
  letI : Nontrivial (G ⧸ H) := Function.Surjective.nontrivial hbij.2
  intro hpc
  exact sumOperation_not_polynomiallyComplete_addGroup
    (hpc.of_surjective (g.inverseOfBijective hbij) (g.inverseOfBijective_surjective hbij))

theorem IsLinear.not_polynomiallyComplete_image [Finite D] [Nontrivial E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (hlinear : IsLinear wD)
    (f : OperationHom wD wE) (hsurj : Function.Surjective f) (hr : 2 ≤ r) :
    ¬PolynomiallyComplete wE := by
  obtain ⟨_, ⟨witness⟩⟩ := hlinear
  letI : Finite (∀ i, ZMod (witness.prime i)) := Finite.of_equiv D witness.equiv
  have hbij : Function.Bijective witness.operationHom := witness.equiv.bijective
  let g := f.comp (witness.operationHom.inverseOfBijective hbij)
  exact g.not_polynomiallyComplete_sum_image
    (hsurj.comp (witness.operationHom.inverseOfBijective_surjective hbij)) hr

end ImpDichotomy.Algebra

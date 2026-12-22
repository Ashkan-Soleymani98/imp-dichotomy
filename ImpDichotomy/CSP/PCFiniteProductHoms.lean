import ImpDichotomy.CSP.PCProductHomFactorization
import ImpDichotomy.CSP.ProductObstructions

/-! # Every nontrivial PC image of a finite product depends on one factor

This is the finite-product homomorphism formulation of Zhuk Corollary
7.16.1. The induction splits off one actual coordinate and strictly
decreases the number of remaining coordinates. For an empty index type
the source is a singleton, so a nontrivial onto image is impossible.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCProductMaps

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {K : Type}
  [Fintype K] [Nontrivial K] {r : ℕ}

noncomputable def splitProductHom
    (w : ∀ i, (Fin r → A i) → A i) (i : I) :
    OperationHom
      (Algebra.productOperation (w i) (Relations.productOperation (fun j : {j // j ≠ i} => w j)))
      (Relations.productOperation w) := by
  classical
  refine ⟨(Equiv.piSplitAt i A).symm,?_⟩
  intro args
  funext j
  by_cases hji : j = i
  · subst j
    simp [Equiv.piSplitAt,Algebra.productOperation,Relations.productOperation]
  · simp [Equiv.piSplitAt,Algebra.productOperation,Relations.productOperation,hji]

theorem factor_finite_product_hom
    {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    {v : (Fin r → K) → K} (hv : IsSpecialWeakNearUnanimity v)
    (hpc : PolynomiallyComplete v) (hnoK : NoProperBinaryAbsorber v) (hncK : NoProperCenter v)
    (f : OperationHom (Relations.productOperation w) v) (hsurj : Function.Surjective f) :
    ∃ i : I, ∃ g : OperationHom (w i) v,
      Function.Surjective g ∧ ∀ a, f a = g (a i) := by
  classical
  by_cases hI : Nonempty I
  · let i : I := Classical.choice hI
    let tail := fun j : {j // j ≠ i} => w j
    let e := splitProductHom w i
    let q := f.comp e
    have he : Function.Surjective e := (Equiv.piSplitAt i A).symm.surjective
    have hq : Function.Surjective q := hsurj.comp he
    rcases factor_product_hom (hw i) (productOperation_special tail (fun j => hw j)) hv
      (hno i) (hnc i) (product_noProperCenter tail (fun j => hw j) (fun j => hnc j))
      hpc hnoK hncK q hq with hleft | hright
    · obtain ⟨g,hg,hfactor⟩ := hleft
      refine ⟨i,g,hg,?_⟩
      intro a
      have h := hfactor (a i) (fun j => a j)
      have heq : e (a i,fun j => a j) = a := (Equiv.piSplitAt i A).symm_apply_apply a
      change f (e (a i,fun j => a j)) = g (a i) at h
      rwa [heq] at h
    · obtain ⟨g,hg,hfactor⟩ := hright
      obtain ⟨j,g',hg',hj⟩ := factor_finite_product_hom
        (I := {j // j ≠ i}) (A := fun j => A j) tail (fun j => hw j)
        (fun j => hno j) (fun j => hnc j) hv hpc hnoK hncK g hg
      refine ⟨j.val,g',hg',?_⟩
      intro a
      have h := hfactor (a i) (fun j => a j)
      have heq : e (a i,fun j => a j) = a := (Equiv.piSplitAt i A).symm_apply_apply a
      change f (e (a i,fun j => a j)) = g (fun j => a j) at h
      rw [heq,hj] at h
      exact h
  · haveI : IsEmpty I := not_nonempty_iff.mp hI
    obtain ⟨k,l,hkl⟩ := exists_pair_ne K
    obtain ⟨a,ha⟩ := hsurj k
    obtain ⟨b,hb⟩ := hsurj l
    exact (hkl (ha.symm.trans ((congrArg f (Subsingleton.elim a b)).trans hb))).elim
termination_by Fintype.card I
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := i) (by simp)

end ImpDichotomy.CSP.AlgebraicReductions.PCProductMaps

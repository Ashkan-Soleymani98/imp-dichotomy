import ImpDichotomy.CSP.PCBinaryFactors
import ImpDichotomy.CSP.PCHomFibers
import ImpDichotomy.Algebra.FunctionalRelationHoms

/-!
# Nonempty pinned fibers in a PC subdirect product

This is the binary-representation step in Zhuk Corollary 7.13.2. All
coordinates except one are pinned to specified values. Each nonfull
binary factor from the remaining coordinate is an actual surjective
homomorphism onto a PC factor, so its pinned fiber is an actual PC
congruence class. A nonempty full fiber is their finite intersection.
Empty fibers are retained as an explicit alternative.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D I : Type} {r : ℕ}

theorem IsPCSubuniverse.finite_intersection [Fintype I]
    {w : (Fin r → D) → D} (C : I → Set D) (hC : ∀ i, IsPCSubuniverse w (C i)) :
    IsPCSubuniverse w {a | ∀ i, a ∈ C i} := by
  classical
  have hall (S : Finset I) : IsPCSubuniverse w {a | ∀ i ∈ S, a ∈ C i} := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Set.setOf_true] using (IsPCSubuniverse.univ (w := w))
    | @insert i S hi ih =>
        simpa only [Finset.mem_insert, forall_eq_or_imp] using (hC i).inter ih
  simpa only [Finset.mem_univ, forall_const] using hall Finset.univ

variable {A : I → Type} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]

theorem pc_nonempty_pinned_fiber_isPC
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (root : I) (hpc : ∀ i, i ≠ root → PolynomiallyComplete (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (base : ∀ i, A i)
    (hne : ({d : A root | Function.update base root d ∈ R} : Set (A root)).Nonempty) :
    IsPCSubuniverse (w root) {d : A root | Function.update base root d ∈ R} := by
  classical
  obtain ⟨d₀, hd₀⟩ := hne
  have hRne : R.Nonempty := ⟨Function.update base root d₀, hd₀⟩
  let C : OtherIndex root → Set (A root) := fun i =>
    {d | (d, base i.val) ∈ binaryProjection R root i.val}
  have hC (i : OtherIndex root) : IsPCSubuniverse (w root) (C i) := by
    by_cases hfull : binaryProjection R root i.val = Set.univ
    · have heq : C i = Set.univ := by
        apply Set.eq_univ_of_forall
        intro d
        change (d, base i.val) ∈ binaryProjection R root i.val
        exact hfull.symm ▸ Set.mem_univ (d, base i.val)
      rw [heq]
      exact .univ
    · have hcompat := binaryProjection_compatible w hR root i.val
      have hsd := hsub.binaryProjection root i.val
      have hfun := (pc_right_subdirect_functional_or_full (hw root) (hw i.val)
        (hpc i.val i.property) (hno i.val) (hnc root) hcompat hsd).resolve_right hfull
      let f := functionalRelationHom hcompat hfun
      have hfpc := hom_fiber_isPCSubuniverse f (functionalRelationHom_surjective hcompat hfun hsd)
        (hw root) (hpc i.val i.property) (hno i.val) (hnc i.val) (base i.val)
      have heq : C i = {d | f d = base i.val} := by
        ext d
        exact functionalRelationHom_mem_iff hcompat hfun d (base i.val)
      rw [heq]
      exact hfpc
  have heq : {d : A root | Function.update base root d ∈ R} =
      {d : A root | ∀ i : OtherIndex root, d ∈ C i} := by
    ext d
    constructor
    · intro hd i
      exact ⟨Function.update base root d, hd, Function.update_self _ _ _,
        Function.update_of_ne i.property _ _⟩
    · intro hd
      apply pc_subdirect_binary_decomposable_except w hw hno hnc root hpc hR hRne hsub
        (Function.update base root d)
      intro i j
      by_cases hi : i = root
      · subst i
        by_cases hj : j = root
        · subst j
          obtain ⟨a, ha, har⟩ := hsub root d
          exact ⟨a, ha, by simpa using har, by simpa using har⟩
        · simpa only [Function.update_self, Function.update_of_ne hj] using hd ⟨j, hj⟩
      · by_cases hj : j = root
        · subst j
          obtain ⟨a, ha, har, hai⟩ := hd ⟨i, hi⟩
          exact ⟨a, ha, by simpa only [Function.update_of_ne hi] using hai,
            by simpa only [Function.update_self] using har⟩
        · refine ⟨Function.update base root d₀, hd₀, ?_, ?_⟩
          · simp only [Function.update_of_ne hi]
          · simp only [Function.update_of_ne hj]
  rw [heq]
  exact IsPCSubuniverse.finite_intersection C hC

theorem pc_pinned_fiber_isPC_or_empty
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (root : I) (hpc : ∀ i, i ≠ root → PolynomiallyComplete (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (base : ∀ i, A i) :
    {d : A root | Function.update base root d ∈ R} = ∅ ∨
      IsPCSubuniverse (w root) {d : A root | Function.update base root d ∈ R} := by
  classical
  by_cases hne : ({d : A root | Function.update base root d ∈ R} : Set (A root)).Nonempty
  · exact Or.inr (pc_nonempty_pinned_fiber_isPC w hw hno hnc root hpc hR hsub base hne)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end ImpDichotomy.CSP.AlgebraicReductions

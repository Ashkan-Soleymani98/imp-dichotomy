import ImpDichotomy.CSP.PCFiniteProductHoms
import ImpDichotomy.CSP.PCHomFibers

/-! # PC congruences and PC subuniverses of obstruction-free products

This proves Zhuk Corollary 7.16.1 for nontrivial PC quotients and Lemma
7.17 for every PC subuniverse, including the empty-intersection and
zero-coordinate cases. A trivial quotient contributes a full class and
is eliminated explicitly. Nontrivial quotients factor through an actual
coordinate homomorphism, whose kernel is a checked PC congruence.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations PCProductMaps

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

theorem pc_product_congruence_coordinate
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (c : OperationCongruence (Relations.productOperation w)) (hc : IsPCCongruence c)
    [Nontrivial (Quotient c.setoid)] :
    ∃ i : I, ∃ d : OperationCongruence (w i), IsPCCongruence d ∧
      ∀ a b, c.setoid.r a b ↔ d.setoid.r (a i) (b i) := by
  classical
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  obtain ⟨i,g,hg,hfactor⟩ := factor_finite_product_hom w hw hno hnc
    (c.quotientOperation_isSpecialWeakNearUnanimity (productOperation_special w hw))
    hc.1 hc.2.1 hc.2.2 c.quotientHom c.quotientHom_surjective
  refine ⟨i,g.kernelCongruence,kernel_isPCCongruence g hg (hw i) hc.1 hc.2.1 hc.2.2,?_⟩
  intro a b
  change c.setoid.r a b ↔ g (a i) = g (b i)
  rw [← hfactor a,← hfactor b]
  exact ⟨Quotient.sound,Quotient.exact⟩

/-- The source's nonempty-product formulation, including a universal
congruence when the definition of PC congruence permits it. -/
theorem pc_product_congruence_coordinate_of_nonempty [Nonempty I]
    [Nonempty (∀ i, A i)]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (c : OperationCongruence (Relations.productOperation w)) (hc : IsPCCongruence c) :
    ∃ i : I, ∃ d : OperationCongruence (w i), IsPCCongruence d ∧
      ∀ a b, c.setoid.r a b ↔ d.setoid.r (a i) (b i) := by
  classical
  rcases subsingleton_or_nontrivial (Quotient c.setoid) with htriv | hnontriv
  · letI := htriv
    let i : I := Classical.arbitrary I
    let base : ∀ j, A j := Classical.arbitrary (∀ j, A j)
    let g := c.quotientHom.comp (coordinateUpdateHom w (fun j => (hw j).1.1) base i)
    have hg : Function.Surjective g := fun k => ⟨base i,Subsingleton.elim _ _⟩
    refine ⟨i,g.kernelCongruence,kernel_isPCCongruence g hg (hw i) hc.1 hc.2.1 hc.2.2,?_⟩
    intro a b
    exact ⟨fun _ => Subsingleton.elim _ _,fun _ => Quotient.exact (Subsingleton.elim _ _)⟩
  · letI := hnontriv
    exact pc_product_congruence_coordinate w hw hno hnc c hc

theorem IsPCSubuniverse.product_factors
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    {B : Set (∀ i, A i)} (hB : IsPCSubuniverse (Relations.productOperation w) B) :
    ∃ C : ∀ i, Set (A i), (∀ i, IsPCSubuniverse (w i) (C i)) ∧
      B = {a | ∀ i, a i ∈ C i} := by
  classical
  induction hB with
  | univ =>
      exact ⟨fun _ => Set.univ,fun _ => .univ,by ext a; simp⟩
  | @inter_class B hB c hc a ih =>
      obtain ⟨C,hC,hBeq⟩ := ih
      rcases subsingleton_or_nontrivial (Quotient c.setoid) with htriv | hnontriv
      · letI := htriv
        refine ⟨C,hC,?_⟩
        rw [← hBeq]
        ext b
        exact ⟨fun h => h.1,fun h => ⟨h,Quotient.exact (Subsingleton.elim _ _)⟩⟩
      · letI := hnontriv
        obtain ⟨i,d,hd,hfactor⟩ := pc_product_congruence_coordinate w hw hno hnc c hc
        let D : Set (A i) := {b | d.setoid.r (a i) b}
        have hD : IsPCSubuniverse (w i) D := hd.class_isPCSubuniverse (a i)
        let C' : ∀ j, Set (A j) := Function.update C i (C i ∩ D)
        have hC' : ∀ j, IsPCSubuniverse (w j) (C' j) := by
          intro j
          by_cases hji : j = i
          · subst j; simpa only [C',Function.update_self] using (hC i).inter hD
          · simpa only [C',Function.update_of_ne hji] using hC j
        refine ⟨C',hC',?_⟩
        ext b
        constructor
        · intro hb j
          have hbC : ∀ j, b j ∈ C j := by
            have hmem := hb.1
            rw [hBeq] at hmem
            exact hmem
          by_cases hji : j = i
          · subst j
            simpa only [C',Function.update_self] using
              (show b i ∈ C i ∩ D from ⟨hbC i,(hfactor a b).mp hb.2⟩)
          · simpa only [C',Function.update_of_ne hji] using hbC j
        · intro hb
          have hbi : b i ∈ C i ∩ D := by
            simpa only [C',Function.update_self] using hb i
          have hbC : ∀ j, b j ∈ C j := by
            intro j
            by_cases hji : j = i
            · subst j; exact hbi.1
            · simpa only [C',Function.update_of_ne hji] using hb j
          refine ⟨?_,(hfactor a b).mpr hbi.2⟩
          rw [hBeq]
          exact hbC

end ImpDichotomy.CSP.AlgebraicReductions

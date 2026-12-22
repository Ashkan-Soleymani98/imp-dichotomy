import ImpDichotomy.CSP.PCSubdirectDecomposition

/-!
# Finite functional binary representation of PC subdirect products

This is the full representation statement of Zhuk Lemma 7.13. The factors
are actual nonfull distinct-coordinate binary projections of the input
relation, enumerated by a finite set. Every PC coordinate of each factor
is uniquely determined by the other coordinate. Factors between two PC
algebras are graphs of actual bijections. The designated exceptional
coordinate formulation is provided as well as the invariant at-most-one
form. Nonemptiness is explicit, including the nullary edge case.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

noncomputable def pcBinaryFactors (R : Set (∀ i, A i)) : Finset (I × I) := by
  classical
  exact Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ binaryProjection R p.1 p.2 ≠ Set.univ)

omit [∀ i, Fintype (A i)] in
@[simp] theorem mem_pcBinaryFactors (R : Set (∀ i, A i)) (p : I × I) :
    p ∈ pcBinaryFactors R ↔ p.1 ≠ p.2 ∧ binaryProjection R p.1 p.2 ≠ Set.univ := by
  classical
  simp [pcBinaryFactors]

theorem pc_subdirect_mem_iff_binary_factors
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (hpc : AtMostOneNonPC w) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (hne : R.Nonempty) (hsub : IsSubdirectRelation R) (a : ∀ i, A i) :
    a ∈ R ↔ ∀ p ∈ pcBinaryFactors R, (a p.1, a p.2) ∈ binaryProjection R p.1 p.2 := by
  classical
  constructor
  · intro ha p _
    exact ⟨a, ha, rfl, rfl⟩
  · intro ha
    apply pc_subdirect_binary_decomposable w hw hno hnc hpc hR hne hsub a
    intro i j
    by_cases hij : i = j
    · subst j
      obtain ⟨b, hb, hbi⟩ := hsub i (a i)
      exact ⟨b, hb, hbi, hbi⟩
    · by_cases hfull : binaryProjection R i j = Set.univ
      · exact hfull.symm ▸ Set.mem_univ _
      · exact ha (i, j) ((mem_pcBinaryFactors R _).mpr ⟨hij, hfull⟩)

theorem pc_binary_factor_functional
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (p : I × I) (hp : p ∈ pcBinaryFactors R) :
    (PolynomiallyComplete (w p.1) → ∀ b : A p.2,
      ∃! a : A p.1, (a, b) ∈ binaryProjection R p.1 p.2) ∧
    (PolynomiallyComplete (w p.2) → ∀ a : A p.1,
      ∃! b : A p.2, (a, b) ∈ binaryProjection R p.1 p.2) := by
  have hproper := ((mem_pcBinaryFactors R p).mp hp).2
  have hcompat := binaryProjection_compatible w hR p.1 p.2
  have hsd := hsub.binaryProjection p.1 p.2
  constructor
  · intro hpc
    exact pc_subdirect_functional_of_proper (hw p.1) (hw p.2) hpc (hno p.1) (hnc p.2)
      hcompat hsd hproper
  · intro hpc
    exact (pc_right_subdirect_functional_or_full (hw p.1) (hw p.2) hpc (hno p.2) (hnc p.1)
      hcompat hsd).resolve_right hproper

/-- Exact finite binary-factor form of source Lemma 7.13. -/
theorem pc_subdirect_finite_binary_representation
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (hpc : AtMostOneNonPC w) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (hne : R.Nonempty) (hsub : IsSubdirectRelation R) :
    ∃ F : Finset (I × I),
      (∀ a : ∀ i, A i, a ∈ R ↔ ∀ p ∈ F, (a p.1, a p.2) ∈ binaryProjection R p.1 p.2) ∧
      ∀ p ∈ F, p.1 ≠ p.2 ∧
        (PolynomiallyComplete (w p.1) → ∀ b : A p.2,
          ∃! a : A p.1, (a, b) ∈ binaryProjection R p.1 p.2) ∧
        (PolynomiallyComplete (w p.2) → ∀ a : A p.1,
          ∃! b : A p.2, (a, b) ∈ binaryProjection R p.1 p.2) := by
  refine ⟨pcBinaryFactors R, pc_subdirect_mem_iff_binary_factors w hw hno hnc hpc hR hne hsub, ?_⟩
  intro p hp
  exact ⟨((mem_pcBinaryFactors R p).mp hp).1, pc_binary_factor_functional w hw hno hnc hR hsub p hp⟩

theorem pc_pc_binary_factor_graph_equiv
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (p : I × I) (hp : p ∈ pcBinaryFactors R)
    (hpc₁ : PolynomiallyComplete (w p.1)) (hpc₂ : PolynomiallyComplete (w p.2)) :
    ∃ e : A p.1 ≃ A p.2, ∀ a b, (a, b) ∈ binaryProjection R p.1 p.2 ↔ e a = b :=
  pc_pc_subdirect_graph_equiv_of_proper (hw p.1) (hw p.2) hpc₁ hpc₂ (hno p.1) (hno p.2)
    (hnc p.1) (hnc p.2) (binaryProjection_compatible w hR p.1 p.2) (hsub.binaryProjection p.1 p.2)
    (((mem_pcBinaryFactors R p).mp hp).2)

/-- The paper's literal formulation with one named exceptional coordinate. -/
theorem pc_subdirect_binary_decomposable_except
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (exception : I) (hpc : ∀ i, i ≠ exception → PolynomiallyComplete (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hne : R.Nonempty) (hsub : IsSubdirectRelation R) : IsBinaryDecomposable R := by
  classical
  apply pc_subdirect_binary_decomposable w hw hno hnc ?_ hR hne hsub
  intro i j hij
  by_cases hie : i = exception
  · right
    exact hpc j (fun hje => hij (hie.trans hje.symm))
  · exact Or.inl (hpc i hie)

end ImpDichotomy.CSP.AlgebraicReductions

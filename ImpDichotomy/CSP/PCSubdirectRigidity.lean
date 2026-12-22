import ImpDichotomy.CSP.PCBinaryFactors

/-!
# Rigidity of nested PC subdirect products

A compatible nonempty subdirect subset of a PC subdirect product is the
whole relation if it cannot shrink a full distinct-coordinate binary
projection. Proper binary projections are already graphs of bijections,
so subdirectness forces equality there automatically. The full binary
representation then gives equality of the actual tuple relations.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

theorem pc_subdirect_subset_eq_of_full_binary
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (hpc : ∀ i, PolynomiallyComplete (w i))
    {R C : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hRsub : IsSubdirectRelation R) (hCR : C ⊆ R)
    (hC : IsSubuniverse (Relations.productOperation w) C)
    (hCne : C.Nonempty) (hCsub : IsSubdirectRelation C)
    (hfull : ∀ i j, i ≠ j → binaryProjection R i j = Set.univ →
      binaryProjection C i j = Set.univ) : C = R := by
  classical
  apply Set.Subset.antisymm hCR
  intro a ha
  apply pc_subdirect_binary_decomposable w hw hno hnc (fun i _ _ => Or.inl (hpc i))
    hC hCne hCsub a
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨b, hb, hbi⟩ := hCsub i (a i)
    exact ⟨b, hb, hbi, hbi⟩
  · by_cases hRfull : binaryProjection R i j = Set.univ
    · exact (hfull i j hij hRfull).symm ▸ Set.mem_univ _
    · have hfunctional := (pc_right_subdirect_functional_or_full (hw i) (hw j) (hpc j)
        (hno j) (hnc i) (binaryProjection_compatible w hR i j) (hRsub.binaryProjection i j)).resolve_right hRfull
      obtain ⟨b, hb, hbi⟩ := hCsub i (a i)
      have hbPair : (a i, b j) ∈ binaryProjection R i j := ⟨b, hCR hb, hbi, rfl⟩
      have haPair : (a i, a j) ∈ binaryProjection R i j := ⟨a, ha, rfl, rfl⟩
      have hbj : b j = a j := (hfunctional (a i)).unique hbPair haPair
      exact ⟨b, hb, hbi, hbj⟩

end ImpDichotomy.CSP.AlgebraicReductions

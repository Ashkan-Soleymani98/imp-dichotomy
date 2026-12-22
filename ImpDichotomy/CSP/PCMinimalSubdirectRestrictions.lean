import ImpDichotomy.CSP.PCProjection

/-! # The PC case of Zhuk Lemma 8.5 -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

theorem pc_minimal_subdirect_restriction
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (C : ∀ i, Set (A i))
    (hC : ∀ i, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w i)) (C i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) :
    ∀ i, ∀ a ∈ C i, ∃ row ∈ R, (∀ j, row j ∈ C j) ∧ row i = a := by
  intro i a ha
  have hprojectionNe : (restrictedCoordinateProjection C R i).Nonempty := by
    obtain ⟨row,hrow,hrowC⟩ := hne
    exact ⟨row i,row,hrow,hrowC,rfl⟩
  have hprojectionPC := pc_nonempty_restricted_projection_isPC w hw C
    (fun j => (hC j).2.1) hR hsub i (hno i) (hnc i) hprojectionNe
  have hprojectionSub : restrictedCoordinateProjection C R i ⊆ C i := by
    rintro b ⟨row,hrow,hrowC,hrowi⟩
    exact hrowi ▸ hrowC i
  have heq := (hC i).2.2 _ hprojectionNe hprojectionSub hprojectionPC
  have hmem : a ∈ restrictedCoordinateProjection C R i := heq.symm ▸ ha
  exact hmem

end ImpDichotomy.CSP.AlgebraicReductions

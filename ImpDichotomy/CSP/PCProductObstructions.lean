import ImpDichotomy.CSP.PCSubdirectRigidity
import ImpDichotomy.CSP.RelationProjectionHoms
import ImpDichotomy.CSP.CenterProducts

/-!
# No absorbers or centers in PC subdirect products

This proves the obstruction-exclusion consequence of Zhuk 7.13–7.15
directly from the checked binary representation. A nonempty absorber or
center projects fully onto every coordinate. It cannot shrink a full
binary projection, since binary products of the factors have no such
obstruction. Proper binary projections are bijective graphs and hence
also cannot shrink under subdirectness. The actual tuple relation is
therefore unchanged by PC subdirect rigidity.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

omit [Fintype I] [∀ i, Fintype (A i)] in
private theorem tupleImage_subdirect_of_coordinate_images_full
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R) (B : Set R)
    (hfull : ∀ i, relationCoordinateHom w hR i '' B = Set.univ) :
    IsSubdirectRelation (relationTupleHom w hR '' B) := by
  intro i a
  have ha : a ∈ relationCoordinateHom w hR i '' B := (hfull i).symm ▸ Set.mem_univ a
  obtain ⟨b, hb, hbi⟩ := ha
  exact ⟨b.val, ⟨b, hb, rfl⟩, hbi⟩

theorem pc_subdirect_noProperBinaryAbsorber
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (hpc : ∀ i, PolynomiallyComplete (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) : NoProperBinaryAbsorber (restrictedOperation hR) := by
  classical
  intro B hBne hB
  let C : Set (∀ i, A i) := relationTupleHom w hR '' B
  have hCne : C.Nonempty := hBne.image (relationTupleHom w hR)
  have hCclosed : IsSubuniverse (Relations.productOperation w) C :=
    (relationTupleHom w hR).image_isSubuniverse hB.closed
  have hCR : C ⊆ R := by
    rintro a ⟨b, _, rfl⟩
    exact b.property
  have hcoordinateFull (i : I) : relationCoordinateHom w hR i '' B = Set.univ := by
    have hsurj := relationCoordinateHom_surjective w hR hsub i
    have habs := hB.image (relationCoordinateHom w hR i)
    rw [Set.image_univ_of_surjective hsurj] at habs
    exact hno i _ (hBne.image _) habs
  have hCsub : IsSubdirectRelation C :=
    tupleImage_subdirect_of_coordinate_images_full w hR B hcoordinateFull
  have hfull : ∀ i j, i ≠ j → binaryProjection R i j = Set.univ →
      binaryProjection C i j = Set.univ := by
    intro i j _ hij
    have habs := hB.image (relationPairHom w hR i j)
    rw [relationPairHom_image_univ, relationPairHom_image, hij] at habs
    have hpairne : (binaryProjection C i j).Nonempty := by
      obtain ⟨a, ha⟩ := hCne
      exact ⟨(a i, a j), a, ha, rfl, rfl⟩
    exact (hno i).product (hw i).1.1 (hno j) _ hpairne habs
  have hCeq : C = R := pc_subdirect_subset_eq_of_full_binary w hw hno hnc hpc hR hsub
    hCR hCclosed hCne hCsub hfull
  apply Set.eq_univ_of_forall
  intro a
  have ha : a.val ∈ C := hCeq.symm ▸ a.property
  obtain ⟨b, hb, hba⟩ := ha
  exact (Subtype.ext hba) ▸ hb

theorem pc_subdirect_noProperCenter
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (hpc : ∀ i, PolynomiallyComplete (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) : NoProperCenter (restrictedOperation hR) := by
  classical
  intro B hBne hB
  let C : Set (∀ i, A i) := relationTupleHom w hR '' B
  have hCne : C.Nonempty := hBne.image (relationTupleHom w hR)
  have hCclosed : IsSubuniverse (Relations.productOperation w) C :=
    (relationTupleHom w hR).image_isSubuniverse hB.closed
  have hCR : C ⊆ R := by
    rintro a ⟨b, _, rfl⟩
    exact b.property
  have hcoordinateFull (i : I) : relationCoordinateHom w hR i '' B = Set.univ := by
    have hsurj := relationCoordinateHom_surjective w hR hsub i
    have hcenter := hB.image_of_nonempty (relationCoordinateHom w hR i) hsurj hBne
    exact hnc i _ (hBne.image _) hcenter
  have hCsub : IsSubdirectRelation C :=
    tupleImage_subdirect_of_coordinate_images_full w hR B hcoordinateFull
  have hfull : ∀ i j, i ≠ j → binaryProjection R i j = Set.univ →
      binaryProjection C i j = Set.univ := by
    intro i j _ hij
    have hsurj : Function.Surjective (relationPairHom w hR i j) := by
      intro p
      have hp : p ∈ binaryProjection R i j := hij.symm ▸ Set.mem_univ p
      obtain ⟨a, ha, hai, haj⟩ := hp
      exact ⟨⟨a, ha⟩, Prod.ext hai haj⟩
    have hcenter := hB.image_of_nonempty (relationPairHom w hR i j) hsurj hBne
    rw [relationPairHom_image] at hcenter
    have hpairne : (binaryProjection C i j).Nonempty := by
      obtain ⟨a, ha⟩ := hCne
      exact ⟨(a i, a j), a, ha, rfl, rfl⟩
    exact NoProperCenter.product (hw i) (hnc i) (hnc j) _ hpairne hcenter
  have hCeq : C = R := pc_subdirect_subset_eq_of_full_binary w hw hno hnc hpc hR hsub
    hCR hCclosed hCne hCsub hfull
  apply Set.eq_univ_of_forall
  intro a
  have ha : a.val ∈ C := hCeq.symm ▸ a.property
  obtain ⟨b, hb, hba⟩ := ha
  exact (Subtype.ext hba) ▸ hb

end ImpDichotomy.CSP.AlgebraicReductions

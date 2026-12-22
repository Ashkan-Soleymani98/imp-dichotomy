import ImpDichotomy.CSP.RelationStructuralRestrictions
import ImpDichotomy.CSP.StructuralSubuniverses

/-!
# Nonempty structural restrictions with only the displayed projection onto

The existential coordinates of a compatible relation need not project
onto their ambient carriers. A common actual restricted row supplies the
nonempty guards for central pullbacks. Only the final displayed coordinate
is required to be onto. These are the absorbing and guarded central
projection constructions used in source 8.1.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E I : Type} {A : I → Type} {r : ℕ}

theorem IsCenter.preimage_of_nonempty
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {C : Set E} (hC : IsCenter wE C) (f : OperationHom wD wE)
    (hw : IsSpecialWeakNearUnanimity wD) (hne : (f ⁻¹' C).Nonempty) :
    IsCenter wD (f ⁻¹' C) := by
  obtain ⟨_, ⟨witness⟩⟩ := hC
  obtain ⟨a₀, ha₀⟩ := hne
  refine ⟨hw, ⟨{
    carrier := witness.carrier
    finite := witness.finite
    operation := witness.operation
    special := witness.special
    relation := {p | (f p.1, p.2) ∈ witness.relation}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := witness.no_binary_absorber
    center_eq := ?_
  }⟩⟩
  · intro a b hab
    change (f (wD a), witness.operation b) ∈ witness.relation
    rw [f.map_operation]
    exact witness.compatible _ _ hab
  · constructor
    · intro a
      exact witness.subdirect.1 (f a)
    · intro b
      exact ⟨a₀, (witness.mem_iff (f a₀)).mp ha₀ b⟩
  · ext a
    exact witness.mem_iff (f a)

theorem center_hom_family_preimage_of_joint_nonempty [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsCenter (v i) (C i))
    (hne : ∃ d, ∀ i, f i d ∈ C i) :
    IsCenter w {d | ∀ i, f i d ∈ C i} := by
  classical
  obtain ⟨d, hd⟩ := hne
  letI : Nonempty D := ⟨d⟩
  have hpre (i : I) : IsCenter w ((f i) ⁻¹' C i) :=
    (hC i).preimage_of_nonempty (f i) hw ⟨d, hd i⟩
  have hne' : (⋂ i, (f i) ⁻¹' C i).Nonempty := ⟨d, Set.mem_iInter.mpr hd⟩
  simpa only [Set.preimage, Set.iInter_setOf] using
    IsCenter.finite_intersection hw (fun i => (f i) ⁻¹' C i) hpre hne'

theorem center_relation_restriction_of_joint_nonempty [Fintype I]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsCenter (w i) (C i))
    (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) :
    IsCenter (restrictedOperation hR) {row : R | ∀ i, row.val i ∈ C i} := by
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special w hw)
  obtain ⟨row, hrow, hrowC⟩ := hne
  exact center_hom_family_preimage_of_joint_nonempty hwR w
    (relationCoordinateHom w hR) C hC ⟨⟨row, hrow⟩, hrowC⟩

/-- The actual coordinate image after restricting every existential value. -/
def restrictedCoordinateImage (R : Set (∀ i, A i)) (C : ∀ i, Set (A i)) (root : I) :
    Set (A root) := {a | ∃ row ∈ R, (∀ i, row i ∈ C i) ∧ row root = a}

theorem restrictedCoordinateImage_subset (R : Set (∀ i, A i))
    (C : ∀ i, Set (A i)) (root : I) : restrictedCoordinateImage R C root ⊆ C root := by
  rintro a ⟨row, _, hrow, rfl⟩
  exact hrow root

theorem restrictedCoordinateImage_nonempty {R : Set (∀ i, A i)}
    {C : ∀ i, Set (A i)} (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) (root : I) :
    (restrictedCoordinateImage R C root).Nonempty := by
  obtain ⟨row, hrow, hrowC⟩ := hne
  exact ⟨row root, row, hrow, hrowC, rfl⟩

theorem relationCoordinateHom_image_restriction
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (root : I) :
    relationCoordinateHom w hR root '' {row : R | ∀ i, row.val i ∈ C i} =
      restrictedCoordinateImage R C root := by
  ext a
  constructor
  · rintro ⟨row, hrow, hval⟩
    exact ⟨row.val, row.property, hrow, hval⟩
  · rintro ⟨row, hrow, hrowC, hval⟩
    exact ⟨⟨row, hrow⟩, hrowC, hval⟩

theorem center_restrictedCoordinateImage_of_nonempty [Fintype I]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsCenter (w i) (C i))
    (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) (root : I)
    (honto : ∀ a : A root, ∃ row ∈ R, row root = a) :
    IsCenter (w root) (restrictedCoordinateImage R C root) := by
  have hcenter := center_relation_restriction_of_joint_nonempty w hw hR C hC hne
  have hsurj : Function.Surjective (relationCoordinateHom w hR root) := by
    intro a
    obtain ⟨row, hrow, hval⟩ := honto a
    exact ⟨⟨row, hrow⟩, hval⟩
  have hne' : {row : R | ∀ i, row.val i ∈ C i}.Nonempty := by
    obtain ⟨row, hrow, hrowC⟩ := hne
    exact ⟨⟨row, hrow⟩, hrowC⟩
  simpa only [relationCoordinateHom_image_restriction] using
    hcenter.image_of_nonempty (relationCoordinateHom w hR root) hsurj hne'

theorem absorbing_restrictedCoordinateImage
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (w i) (C i))
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (w i) Set.univ (C i) term)
    (root : I) (honto : ∀ a : A root, ∃ row ∈ R, row root = a) :
    BinaryAbsorbs (w root) Set.univ (restrictedCoordinateImage R C root) := by
  have hsurj : Function.Surjective (relationCoordinateHom w hR root) := by
    intro a
    obtain ⟨row, hrow, hval⟩ := honto a
    exact ⟨⟨row, hrow⟩, hval⟩
  have h := (binary_relation_restriction w hR C hC term hterm).image
    (relationCoordinateHom w hR root)
  simpa only [Set.image_univ_of_surjective hsurj,
    relationCoordinateHom_image_restriction] using h

/-- The image retains the specified syntactic term, rather than choosing
an unrelated absorption witness. -/
theorem absorbsWith_image
    {J : Type} {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wD wE) {A B : Set D} (hBA : B ⊆ A)
    (term : AlgebraTerm r J) (hterm : AbsorbsWith wD A B term) :
    AbsorbsWith wE (f '' A) (f '' B) term := by
  classical
  intro b hb j hj
  have hex (i : J) : ∃ a ∈ A, f a = b i ∧ (i ≠ j → a ∈ B) := by
    by_cases hij : i = j
    · obtain ⟨a, ha, hab⟩ := hb i
      exact ⟨a, ha, hab, fun h => (h hij).elim⟩
    · obtain ⟨a, ha, hab⟩ := hj i hij
      exact ⟨a, hBA ha, hab, fun _ => ha⟩
  choose a ha hab haB using hex
  refine ⟨term.eval wD a, hterm a ha j haB, ?_⟩
  rw [f.map_term]
  exact congrArg (fun args => term.eval wE args) (funext hab)

theorem absorbsWith_image_of_surjective
    {J : Type} {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wD wE) (hsurj : Function.Surjective f)
    {B : Set D} (term : AlgebraTerm r J) (hterm : AbsorbsWith wD Set.univ B term) :
    AbsorbsWith wE Set.univ (f '' B) term := by
  classical
  intro b _ j hj
  have hex (i : J) : ∃ a : D, f a = b i ∧ (i ≠ j → a ∈ B) := by
    by_cases hij : i = j
    · obtain ⟨a, ha⟩ := hsurj (b i)
      exact ⟨a, ha, fun h => (h hij).elim⟩
    · obtain ⟨a, ha, hab⟩ := hj i hij
      exact ⟨a, hab, fun _ => ha⟩
  choose a ha haB using hex
  refine ⟨term.eval wD a, hterm a (fun _ => Set.mem_univ _) j haB, ?_⟩
  rw [f.map_term]
  exact congrArg (fun args => term.eval wE args) (funext ha)

theorem absorbing_restrictedCoordinateImage_with
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (w i) Set.univ (C i) term)
    (root : I) (honto : ∀ a : A root, ∃ row ∈ R, row root = a) :
    AbsorbsWith (w root) Set.univ (restrictedCoordinateImage R C root) term := by
  have hsurj : Function.Surjective (relationCoordinateHom w hR root) := by
    intro a
    obtain ⟨row, hrow, hval⟩ := honto a
    exact ⟨⟨row, hrow⟩, hval⟩
  simpa only [relationCoordinateHom_image_restriction] using
    absorbsWith_image_of_surjective (relationCoordinateHom w hR root) hsurj term
      (binary_relation_restriction_with w hR C term hterm)

theorem minimal_center_restrictedCoordinateImage [Fintype I]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsCenter (w i) (C i))
    (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) (root : I)
    (honto : ∀ a : A root, ∃ row ∈ R, row root = a)
    (hmin : IsMinimalNonemptySubuniverseOf (IsCenter (w root)) (C root)) :
    restrictedCoordinateImage R C root = C root :=
  hmin.2.2 _ (restrictedCoordinateImage_nonempty hne root)
    (restrictedCoordinateImage_subset R C root)
    (center_restrictedCoordinateImage_of_nonempty w hw hR C hC hne root honto)

theorem minimal_absorbing_restrictedCoordinateImage
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (w i) (C i))
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (w i) Set.univ (C i) term)
    (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) (root : I)
    (honto : ∀ a : A root, ∃ row ∈ R, row root = a)
    (hmin : IsMinimalNonemptySubuniverseOf
      (fun B => IsSubuniverse (w root) B ∧ AbsorbsWith (w root) Set.univ B term) (C root)) :
    restrictedCoordinateImage R C root = C root := by
  apply hmin.2.2 _ (restrictedCoordinateImage_nonempty hne root)
    (restrictedCoordinateImage_subset R C root)
  exact ⟨(absorbing_restrictedCoordinateImage w hR C hC term hterm root honto).closed,
    absorbing_restrictedCoordinateImage_with w hR C term hterm root honto⟩

end ImpDichotomy.CSP.AlgebraicReductions

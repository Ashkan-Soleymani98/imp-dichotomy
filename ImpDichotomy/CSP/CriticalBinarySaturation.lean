import ImpDichotomy.CSP.BinarySuccessorSaturation
import ImpDichotomy.CSP.BinaryRelationDecomposition

/-!
# Binary critical tables supply the successor enlargement hypotheses

The endpoint congruences and their irreducibility below are derived from
the actual critical table.  No binary class correspondence, successor
matching, or strict-extension certificate is supplied to the conclusion.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]
  {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}

theorem binaryProjection_pairRectangular {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (hrect : RectangularAt R i) :
    PairRectangular (binaryProjection R i j) := by
  intro a a' b b' hab ha'b ha'b'
  obtain ⟨u, hu, hui, huj⟩ := ha'b'
  have hfork : (a', a) ∈ coordinateFork R i := by
    rw [coordinateFork_eq_binaryLeftFork hij hcover]
    exact ⟨b, ha'b, hab⟩
  have hmem := hrect u hu a (hui.symm ▸ hfork)
  exact ⟨Function.update u i a, hmem, Function.update_self _ _ _,
    (Function.update_of_ne hij.symm _ _).trans huj⟩

theorem binaryLeftCongruence_eq_coordinate (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (hrect : RectangularAt R i) :
    binaryLeftCongruence (binaryProjection_compatible w hR i j)
        (hsub.binaryProjection i j)
        (binaryProjection_pairRectangular hij hcover hrect) =
      coordinateCongruence w hR hsub i hrect := by
  apply OperationCongruence.ext
  intro a b
  exact (Eq.to_iff (congrArg (fun S => (a, b) ∈ S)
    (coordinateFork_eq_binaryLeftFork hij hcover))).symm

theorem binaryRightCongruence_eq_coordinate (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R) :
    binaryRightCongruence (binaryProjection_compatible w hR i j)
        (hsub.binaryProjection i j)
        (binaryProjection_pairRectangular hij hcover (hrect i)) =
      coordinateCongruence w hR hsub j (hrect j) := by
  apply OperationCongruence.ext
  intro a b
  exact (Eq.to_iff (congrArg (fun S => (a, b) ∈ S)
    (coordinateFork_eq_binaryRightFork hij hcover))).symm

omit [DecidableEq I] in
theorem mem_iff_mem_binaryProjection {i j : I} (hcover : ∀ q, q = i ∨ q = j)
    (a : ∀ q, A q) : a ∈ R ↔ (a i, a j) ∈ binaryProjection R i j := by
  constructor
  · intro ha
    exact ⟨a, ha, rfl, rfl⟩
  · rintro ⟨b, hb, hbi, hbj⟩
    have heq : b = a := by
      funext q
      rcases hcover q with rfl | rfl
      · exact hbi
      · exact hbj
    exact heq ▸ hb

theorem rectangular_of_pairRectangular {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (hrect : PairRectangular (binaryProjection R i j)) :
    IsRectangular R := by
  intro q
  rcases hcover q with hq | hq
  · subst q
    intro a ha b hfork
    obtain ⟨z, haz, hbz⟩ := coordinateFork_subset_binaryLeftFork hij hfork
    apply (mem_iff_mem_binaryProjection hcover _).mpr
    rw [Function.update_self, Function.update_of_ne hij.symm]
    exact hrect hbz haz ⟨a, ha, rfl, rfl⟩
  · subst q
    intro a ha b hfork
    have hfork' : (a j, b) ∈ binaryRightFork (binaryProjection R i j) := by
      rw [← coordinateFork_eq_binaryRightFork hij hcover]
      exact hfork
    obtain ⟨z, hza, hzb⟩ := hfork'
    apply (mem_iff_mem_binaryProjection hcover _).mpr
    rw [Function.update_of_ne hij, Function.update_self]
    exact hrect ⟨a, ha, rfl, rfl⟩ hza hzb

def binarySuccessorExtension (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R) : Set (∀ q, A q) :=
  {a | (a i, a j) ∈ successorSaturation (binaryProjection_compatible w hR i j)
    (hsub.binaryProjection i j)
    (binaryProjection_pairRectangular hij hcover (hrect i))}

theorem mem_binarySuccessorExtension_iff
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R)
    (a : ∀ q, A q) :
    a ∈ binarySuccessorExtension hR hsub hij hcover hrect ↔
      ∃ b ∈ R,
        (congruenceSuccessor (coordinateCongruence w hR hsub i (hrect i))).setoid.r (a i) (b i) ∧
        (congruenceSuccessor (coordinateCongruence w hR hsub j (hrect j))).setoid.r (a j) (b j) := by
  change (∃ u z, (u, z) ∈ binaryProjection R i j ∧
    (congruenceSuccessor _).setoid.r (a i) u ∧
    (congruenceSuccessor _).setoid.r (a j) z) ↔ _
  rw [binaryLeftCongruence_eq_coordinate hR hsub hij hcover (hrect i),
    binaryRightCongruence_eq_coordinate hR hsub hij hcover hrect]
  constructor
  · rintro ⟨u, z, ⟨b, hb, hbi, hbj⟩, hau, haz⟩
    exact ⟨b, hb, hbi.symm ▸ hau, hbj.symm ▸ haz⟩
  · rintro ⟨b, hb, hbi, hbj⟩
    exact ⟨b i, b j, ⟨b, hb, rfl, rfl⟩, hbi, hbj⟩

theorem binarySuccessorExtension_projection
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R)
    (a₀ : ∀ q, A q) :
    binaryProjection (binarySuccessorExtension hR hsub hij hcover hrect) i j =
      successorSaturation (binaryProjection_compatible w hR i j)
        (hsub.binaryProjection i j)
        (binaryProjection_pairRectangular hij hcover (hrect i)) := by
  let S := successorSaturation (binaryProjection_compatible w hR i j)
    (hsub.binaryProjection i j)
    (binaryProjection_pairRectangular hij hcover (hrect i))
  ext p
  constructor
  · rintro ⟨a, ha, hai, haj⟩
    change (a i, a j) ∈ S at ha
    simpa only [hai, haj] using ha
  · intro hp
    let a := Function.update (Function.update a₀ i p.1) j p.2
    have hai : a i = p.1 := by
      simp only [a, Function.update_of_ne hij, Function.update_self]
    have haj : a j = p.2 := Function.update_self _ _ _
    refine ⟨a, ?_, hai, haj⟩
    change (a i, a j) ∈ S
    simpa only [hai, haj] using hp

theorem IsCritical.binarySuccessorExtension_spec [∀ q, Finite (A q)]
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R) :
    R ⊂ binarySuccessorExtension hR.meet_irreducible.closed hsub hij hcover hrect ∧
      IsSubuniverse (productOperation w)
        (binarySuccessorExtension hR.meet_irreducible.closed hsub hij hcover hrect) ∧
      coordinateFork (binarySuccessorExtension hR.meet_irreducible.closed hsub hij hcover hrect) i =
        congruencePairs (congruenceSuccessor
          (coordinateCongruence w hR.meet_irreducible.closed hsub i (hrect i))) ∧
      coordinateFork (binarySuccessorExtension hR.meet_irreducible.closed hsub hij hcover hrect) j =
        congruencePairs (congruenceSuccessor
          (coordinateCongruence w hR.meet_irreducible.closed hsub j (hrect j))) := by
  classical
  have hleft := binaryLeftCongruence_eq_coordinate hR.meet_irreducible.closed hsub hij hcover (hrect i)
  have hright := binaryRightCongruence_eq_coordinate hR.meet_irreducible.closed hsub hij hcover hrect
  have hc : IsIrreducibleCongruence (binaryLeftCongruence
      (binaryProjection_compatible w hR.meet_irreducible.closed i j)
      (hsub.binaryProjection i j)
      (binaryProjection_pairRectangular hij hcover (hrect i))) := by
    rw [hleft]
    exact hR.coordinateCongruence_irreducible hsub i (hrect i)
  have hd : IsIrreducibleCongruence (binaryRightCongruence
      (binaryProjection_compatible w hR.meet_irreducible.closed i j)
      (hsub.binaryProjection i j)
      (binaryProjection_pairRectangular hij hcover (hrect i))) := by
    rw [hright]
    exact hR.coordinateCongruence_irreducible hsub j (hrect j)
  obtain ⟨hstrict, hclosed, _, _, hforki, hforkj⟩ := successorSaturation_spec
    (binaryProjection_compatible w hR.meet_irreducible.closed i j)
    (hsub.binaryProjection i j)
    (binaryProjection_pairRectangular hij hcover (hrect i)) hc hd
  have hex : ∃ a₀ : ∀ q, A q, a₀ ∉ R := by
    by_contra h
    push_neg at h
    exact hR.meet_irreducible.proper (Set.eq_univ_of_forall h)
  obtain ⟨a₀, _⟩ := hex
  have hproj := binarySuccessorExtension_projection hR.meet_irreducible.closed
    hsub hij hcover hrect a₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨fun a ha => hstrict.le ⟨a, ha, rfl, rfl⟩, ?_⟩
    intro heq
    exact hstrict.ne (by rw [← hproj, ← heq])
  · intro rows hrows
    exact hclosed (fun r => rows r i) (fun r => rows r j) hrows
  · rw [coordinateFork_eq_binaryLeftFork hij hcover, hproj, hforki, hleft]
  · rw [coordinateFork_eq_binaryRightFork hij hcover, hproj, hforkj, hright]

theorem IsCritical.binarySuccessorExtension_rectangular [∀ q, Finite (A q)]
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R) :
    IsRectangular (binarySuccessorExtension hR.meet_irreducible.closed hsub hij hcover hrect) := by
  have hc : IsIrreducibleCongruence (binaryLeftCongruence
      (binaryProjection_compatible w hR.meet_irreducible.closed i j)
      (hsub.binaryProjection i j)
      (binaryProjection_pairRectangular hij hcover (hrect i))) := by
    rw [binaryLeftCongruence_eq_coordinate hR.meet_irreducible.closed hsub hij hcover (hrect i)]
    exact hR.coordinateCongruence_irreducible hsub i (hrect i)
  have hd : IsIrreducibleCongruence (binaryRightCongruence
      (binaryProjection_compatible w hR.meet_irreducible.closed i j)
      (hsub.binaryProjection i j)
      (binaryProjection_pairRectangular hij hcover (hrect i))) := by
    rw [binaryRightCongruence_eq_coordinate hR.meet_irreducible.closed hsub hij hcover hrect]
    exact hR.coordinateCongruence_irreducible hsub j (hrect j)
  have hpair := (successorSaturation_spec
    (binaryProjection_compatible w hR.meet_irreducible.closed i j)
    (hsub.binaryProjection i j)
    (binaryProjection_pairRectangular hij hcover (hrect i)) hc hd).2.2.2.1
  obtain ⟨a₀, _, _⟩ := hR.no_dummy i
  apply rectangular_of_pairRectangular hij hcover
  rw [binarySuccessorExtension_projection hR.meet_irreducible.closed hsub hij hcover hrect a₀]
  exact hpair

theorem IsCritical.cover_subset_binarySuccessorExtension [∀ q, Finite (A q)]
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j) (hrect : IsRectangular R)
    {S : Set (∀ q, A q)}
    (hleast : ∀ T, IsSubuniverse (productOperation w) T → R ⊂ T → S ⊆ T) :
    S ⊆ binarySuccessorExtension hR.meet_irreducible.closed hsub hij hcover hrect := by
  have hspec := hR.binarySuccessorExtension_spec hsub hij hcover hrect
  exact hleast _ hspec.2.1 hspec.1

end ImpDichotomy.CSP.Relations

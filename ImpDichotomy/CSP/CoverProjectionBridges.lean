import ImpDichotomy.CSP.OptimalBridges
import ImpDichotomy.CSP.ProjectedForkGrowth

/-!
# A bridge diagonal containing the projection of the compatible cover

This is the second assertion of Zhuk Lemma 8.21.  A nontrivial optimal
diagonal enlarges one coordinate of the actual relation.  The enlarged
relation is compatible and strict, hence contains the least compatible
cover.  Its endpoint projection is the diagonal of an actual composition
of the endpoint bridge and the optimal bridge.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]

omit [DecidableEq I] in
theorem binaryProjection_mono {R S : Set (∀ i, A i)} (hRS : R ⊆ S) (i j : I) :
    binaryProjection R i j ⊆ binaryProjection S i j := by
  rintro p ⟨a, ha, hai, haj⟩
  exact ⟨a, hRS ha, hai, haj⟩

/-- Projecting the concrete one-coordinate extension gives relational
composition, with the orientation of the binary extension made explicit. -/
theorem binaryProjection_coordinateExtension
    (R : Set (∀ i, A i)) {i j : I} (hij : i ≠ j) (δ : Set (A j × A j)) :
    binaryProjection (coordinateExtension R j δ) i j =
      relationCompose (binaryProjection R i j) (flipRelation δ) := by
  ext p
  constructor
  · rintro ⟨a, ⟨b, hb, hδ⟩, hai, haj⟩
    refine ⟨b, ⟨Function.update a j b, hb, ?_, Function.update_self _ _ _⟩, ?_⟩
    · exact (Function.update_of_ne hij _ _).trans hai
    · exact haj ▸ hδ
  · rintro ⟨b, ⟨a, ha, hai, haj⟩, hδ⟩
    change a i = p.1 at hai
    change a j = b at haj
    refine ⟨Function.update a j p.2, ?_, (Function.update_of_ne hij _ _).trans hai,
      Function.update_self _ _ _⟩
    refine ⟨b, ?_, ?_⟩
    · rw [Function.update_idem, ← haj, Function.update_eq_self]
      exact ha
    · simpa only [Function.update_self] using hδ

theorem IsOptimalBridge.diagonal_flip_eq {D : Type} {t : (Fin k → D) → D}
    [Finite D] {c : OperationCongruence t} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c) :
    flipRelation (bridgeDiagonal B) = bridgeDiagonal B := by
  ext p
  exact ⟨fun h => hB.diagonal_symm hc h, fun h => hB.diagonal_symm hc h⟩

/-- Lemma 8.21(2), for the actual least compatible cover `S`.  The only
extra condition is precisely the source's `Opt(ConOne(R,j)) ≠ ConOne(R,j)`.
The optimal bridge itself exists by the theorem in `OptimalBridges`. -/
theorem IsCritical.bridge_contains_cover_projection
    [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R S : Set (∀ i, A i)}
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} [Finite (A j)] (hij : i ≠ j)
    (hrecti : RectangularAt R i) (hrectj : RectangularAt R j)
    (hleast : ∀ T : Set (∀ i, A i), IsSubuniverse (productOperation w) T → R ⊂ T → S ⊆ T)
    {B : Set ((A j × A j) × (A j × A j))}
    (hB : IsOptimalBridge (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj) B)
    (hne : bridgeDiagonal B ≠ coordinateFork R j) :
    IsBridge (coordinateCongruence w hR.meet_irreducible.closed hsub i hrecti)
      (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj)
      (relationCompose (endpointBridge R i j) B) ∧
      binaryProjection S i j ⊆ bridgeDiagonal (relationCompose (endpointBridge R i j) B) := by
  have hcj := hR.coordinateCongruence_irreducible hsub j hrectj
  have hσ : coordinateFork R j ⊆ bridgeDiagonal B := hB.contains_congruence
  have hRR' : R ⊂ coordinateExtension R j (bridgeDiagonal B) := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨subset_coordinateExtension j hσ, ?_⟩
    intro heq
    exact hne (coordinateExtension_eq_reflects hsub j hσ heq).symm
  have hcover : S ⊆ coordinateExtension R j (bridgeDiagonal B) :=
    hleast _ (coordinateExtension_closed w hR.meet_irreducible.closed j hB.bridge.diagonal_compatible) hRR'
  refine ⟨(hR.endpointBridge_isBridge hsub hij hrecti hrectj).compose hB.bridge hcj, ?_⟩
  have hproj := binaryProjection_mono hcover i j
  rw [bridgeDiagonal_compose (hR.endpointBridge_isBridge hsub hij hrecti hrectj) hB.bridge,
    endpointBridge_diagonal]
  rw [binaryProjection_coordinateExtension R hij, hB.diagonal_flip_eq hcj] at hproj
  exact hproj

/-- The cover in Lemma 8.21(2) is constructed from finite criticality, so
the conclusion needs no supplied cover or least-extension premise. -/
theorem IsCritical.exists_bridge_cover_projection
    [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} [Finite (A j)] (hij : i ≠ j)
    (hrecti : RectangularAt R i) (hrectj : RectangularAt R j)
    {B : Set ((A j × A j) × (A j × A j))}
    (hB : IsOptimalBridge (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj) B)
    (hne : bridgeDiagonal B ≠ coordinateFork R j) :
    IsBridge (coordinateCongruence w hR.meet_irreducible.closed hsub i hrecti)
      (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj)
      (relationCompose (endpointBridge R i j) B) ∧
      ∃ S : Set (∀ i, A i), IsSubuniverse (productOperation w) S ∧ R ⊂ S ∧
        (∀ T : Set (∀ i, A i), IsSubuniverse (productOperation w) T → R ⊂ T → S ⊆ T) ∧
        binaryProjection S i j ⊆ bridgeDiagonal (relationCompose (endpointBridge R i j) B) := by
  obtain ⟨S, hS, hRS, hleast⟩ := hR.meet_irreducible.exists_cover
  obtain ⟨hbridge, hproj⟩ := hR.bridge_contains_cover_projection hsub hij hrecti hrectj hleast hB hne
  exact ⟨hbridge, S, hS, hRS, hleast, hproj⟩

end ImpDichotomy.CSP.Relations

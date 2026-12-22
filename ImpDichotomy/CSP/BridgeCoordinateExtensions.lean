import ImpDichotomy.CSP.OptimalBridges
import ImpDichotomy.CSP.BinaryReducedRepairs

/-!
# The exact coordinate-replacement relation of Zhuk 9.13

A triple contains the replacement coordinate and the two auxiliary
bridge coordinates.  Its first projection is a genuine compatible
strict extension of the old table.  Reimposing the congruence on the
last pair restores exactly the original table.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}
  {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)} (i : I)

def bridgeCoordinateExtension (R : Set (∀ j, A j)) (i : I)
    (B : Set ((A i × A i) × (A i × A i))) :
    Set ((∀ j, A j) × (A i × (A i × A i))) :=
  {p | Function.update p.1 i p.2.1 ∈ R ∧ ((p.1 i, p.2.1), p.2.2) ∈ B}

theorem bridgeCoordinateExtension_projection (B : Set ((A i × A i) × (A i × A i))) :
    Prod.fst '' bridgeCoordinateExtension R i B = coordinateExtension R i (Prod.fst '' B) := by
  ext a
  constructor
  · rintro ⟨⟨b, v, u⟩, ⟨hR, hB⟩, rfl⟩
    exact ⟨v, hR, ⟨((b i, v), u), hB, rfl⟩⟩
  · rintro ⟨v, hR, p, hp, heq⟩
    change p.1 = (a i, v) at heq
    exact ⟨(a, v, p.2), ⟨hR, heq ▸ hp⟩, rfl⟩

theorem bridgeCoordinateExtension_closed {c : OperationCongruence (w i)}
    {B : Set ((A i × A i) × (A i × A i))}
    (hR : IsSubuniverse (Relations.productOperation w) R) (hB : IsBridge c c B) :
    IsSubuniverse (Algebra.productOperation (Relations.productOperation w)
      (Algebra.productOperation (w i) (Algebra.productOperation (w i) (w i))))
      (bridgeCoordinateExtension R i B) := by
  intro rows hrows
  constructor
  · change Function.update (Relations.productOperation w (fun q => (rows q).1)) i
      (w i (fun q => (rows q).2.1)) ∈ R
    rw [← productOperation_update]
    exact hR _ (fun q => (hrows q).1)
  · exact hB.compatible (fun q => ((rows q).1 i, (rows q).2.1))
      (fun q => (rows q).2.2) (fun q => (hrows q).2)

theorem bridgeCoordinateExtension_strict {c : OperationCongruence (w i)}
    {B : Set ((A i × A i) × (A i × A i))}
    (hsub : IsSubdirectRelation R) (hfork : coordinateFork R i = congruencePairs c)
    (hB : IsBridge c c B) : R ⊂ Prod.fst '' bridgeCoordinateExtension R i B := by
  rw [bridgeCoordinateExtension_projection]
  apply coordinateExtension_strict hsub
  rw [hfork]
  exact hB.left_projection

theorem least_cover_subset_bridgeCoordinateExtension_projection
    {c : OperationCongruence (w i)} {B : Set ((A i × A i) × (A i × A i))}
    (hR : IsSubuniverse (Relations.productOperation w) R) (hsub : IsSubdirectRelation R)
    (hfork : coordinateFork R i = congruencePairs c) (hB : IsBridge c c B)
    {S : Set (∀ j, A j)}
    (hleast : ∀ T, IsSubuniverse (Relations.productOperation w) T → R ⊂ T → S ⊆ T) :
    S ⊆ Prod.fst '' bridgeCoordinateExtension R i B := by
  rw [bridgeCoordinateExtension_projection]
  apply hleast _ (coordinateExtension_closed w hR i hB.leftProjection_compatible)
  apply coordinateExtension_strict hsub
  rw [hfork]
  exact hB.left_projection

theorem bridgeCoordinateExtension_repair {c : OperationCongruence (w i)}
    {B : Set ((A i × A i) × (A i × A i))}
    (hrect : RectangularAt R i) (hfork : coordinateFork R i = congruencePairs c)
    (hB : IsBridge c c B) {a : ∀ j, A j} {v u₁ u₂ : A i}
    (ha : (a, v, u₁, u₂) ∈ bridgeCoordinateExtension R i B)
    (hu : c.setoid.r u₁ u₂) : a ∈ R := by
  have hav : c.setoid.r (a i) v := (hB.matching _ _ _ _ ha.2).mpr hu
  have hback : (v, a i) ∈ coordinateFork R i := by
    rw [hfork]
    exact c.setoid.symm hav
  have hmem := hrect (Function.update a i v) ha.1 (a i) (by
    simpa only [Function.update_self] using hback)
  simpa only [Function.update_idem, Function.update_eq_self] using hmem

theorem bridgeCoordinateExtension_congruence_projection {c : OperationCongruence (w i)}
    {B : Set ((A i × A i) × (A i × A i))}
    (hrect : RectangularAt R i) (hfork : coordinateFork R i = congruencePairs c)
    (hB : IsBridge c c B) (href : BridgeReflexive B) :
    Prod.fst '' {p ∈ bridgeCoordinateExtension R i B | c.setoid.r p.2.2.1 p.2.2.2} = R := by
  ext a
  constructor
  · rintro ⟨⟨b, v, u₁, u₂⟩, ⟨hmem, hu⟩, rfl⟩
    exact bridgeCoordinateExtension_repair i hrect hfork hB hmem hu
  · intro ha
    refine ⟨(a, a i, a i, a i), ⟨?_, c.setoid.refl _⟩, rfl⟩
    refine ⟨?_, href (a i)⟩
    simpa only [Function.update_eq_self] using ha

end ImpDichotomy.CSP.Relations

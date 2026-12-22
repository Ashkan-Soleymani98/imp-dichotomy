import ImpDichotomy.CSP.EssentialHullMaps
import ImpDichotomy.CSP.CoordinateBlockAlgebras

/-!
# Actual mapped operation values along essential-hull neighbors

Two neighboring tuples in the actual filled hull provide all two-value
input rows. Compatibility and idempotence keep the operation value in
their literal coordinate component. An arbitrary coordinate map carrying
original rows to target rows then maps the entire path to the target
filled hull, with the actual value `Ωᵢ(wᵢ(inputs))`. No commutation of the
coordinate map with the operation or target block containment is assumed.
This supplies the path part of arXiv:1501.04597v2, Lemma 9.5.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra CoordinateBlocks

variable {I : Type} {A B : I → Type} [DecidableEq I] {k : ℕ}

theorem neighbor_operation_reaches (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (a : ∀ i,A i) (ha : a ∈ deletionHull R)
    (i : I) (b : A i) (hb : Function.update a i b ∈ deletionHull R)
    (values : Fin k → A i) (hvalues : ∀ slot,values slot=a i ∨ values slot=b) :
    Reaches (deletionHull R) a (Function.update a i (w i values)) := by
  let rows : Fin k → ∀ i,A i := fun slot => Function.update a i (values slot)
  have hrows (slot : Fin k) : rows slot ∈ deletionHull R := by
    rcases hvalues slot with h | h
    · dsimp only [rows]
      rw [h,Function.update_eq_self]
      exact ha
    · dsimp only [rows]
      rw [h]
      exact hb
  have hpaths (slot : Fin k) : Reaches (deletionHull R) a (rows slot) :=
    Relation.ReflTransGen.single ⟨ha,hrows slot,i,values slot,rfl⟩
  have h := component_closed w (deletionHull_closed w hR) hw a ha rows hpaths
  have heq : productOperation w rows=Function.update a i (w i values) := by
    funext j
    by_cases hji : j=i
    · subst j
      simp only [rows,productOperation,Function.update_self]
    · simp only [rows,productOperation,Function.update_of_ne hji]
      exact hw j (a j)
  exact heq ▸ h

theorem mapped_neighbor_operation_reaches (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsIdempotent (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a : ∀ i,A i) (ha : a ∈ deletionHull R) (i : I) (b : A i)
    (hb : Function.update a i b ∈ deletionHull R)
    (values : Fin k → A i) (hvalues : ∀ slot,values slot=a i ∨ values slot=b) :
    Reaches (deletionHull S) (mapCoordinates Ω a)
      (Function.update (mapCoordinates Ω a) i (Ω i (w i values))) := by
  have h := maps_filledHullPath Ω hΩ (neighbor_operation_reaches w hR hw a ha i b hb values hvalues)
  rw [mapCoordinates_update] at h
  exact h

theorem mapped_neighbor_operation_coordinate (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsIdempotent (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a : ∀ i,A i) (ha : a ∈ deletionHull R) (i : I) (b : A i)
    (hb : Function.update a i b ∈ deletionHull R)
    (values : Fin k → A i) (hvalues : ∀ slot,values slot=a i ∨ values slot=b) :
    Ω i (w i values) ∈ coordinateImage (deletionHull S) (mapCoordinates Ω a) i :=
  ⟨Function.update (mapCoordinates Ω a) i (Ω i (w i values)),
    mapped_neighbor_operation_reaches w hR hw Ω hΩ a ha i b hb values hvalues,Function.update_self _ _ _⟩

end ImpDichotomy.CSP.Relations

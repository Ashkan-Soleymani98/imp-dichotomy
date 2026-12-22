import ImpDichotomy.CSP.BinaryRelationDecomposition

/-!
# Actual coordinate and pair homomorphisms of a relation algebra
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {r : ℕ}

def relationCoordinateHom (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i : I) :
    OperationHom (restrictedOperation hR) (w i) := ⟨fun a => a.val i, fun _ => rfl⟩

theorem relationCoordinateHom_surjective (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (i : I) : Function.Surjective (relationCoordinateHom w hR i) := by
  intro a
  obtain ⟨b, hb, hbi⟩ := hsub i a
  exact ⟨⟨b, hb⟩, hbi⟩

def relationTupleHom (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) :
    OperationHom (restrictedOperation hR) (productOperation w) := ⟨Subtype.val, fun _ => rfl⟩

def relationPairHom (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i j : I) :
    OperationHom (restrictedOperation hR) (Algebra.productOperation (w i) (w j)) :=
  ⟨fun a => (a.val i, a.val j), fun _ => rfl⟩

theorem relationPairHom_image_univ (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i j : I) :
    relationPairHom w hR i j '' Set.univ = binaryProjection R i j := by
  ext p
  constructor
  · rintro ⟨a, _, rfl⟩
    exact ⟨a.val, a.property, rfl, rfl⟩
  · rintro ⟨a, ha, hi, hj⟩
    exact ⟨⟨a, ha⟩, Set.mem_univ _, Prod.ext hi hj⟩

theorem relationPairHom_image (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (B : Set R) (i j : I) :
    relationPairHom w hR i j '' B =
      binaryProjection (relationTupleHom w hR '' B) i j := by
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.val, ⟨a, ha, rfl⟩, rfl, rfl⟩
  · rintro ⟨a, ⟨b, hb, hba⟩, hi, hj⟩
    subst a
    exact ⟨b, hb, Prod.ext hi hj⟩

end ImpDichotomy.CSP.Relations

import ImpDichotomy.CSP.PCFamilyPresentations

/-!
# Retaining one original coordinate alongside PC quotient coordinates

The fresh option coordinate keeps the actual original root value; every
other coordinate is one explicit quotient from a PC class presentation.
The image relation remains compatible and subdirect.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCFamilyPresentation

open Algebra Relations

variable {I : Type} {A : I → Type} {r : ℕ}
variable {w : ∀ i, (Fin r → A i) → A i} {C : ∀ i, Set (A i)} (P : PCFamilyPresentation w C)

def RootCarrier (root : I) : Option P.Index → Type
  | none => A root
  | some q => P.Carrier q

noncomputable instance [∀ i, Fintype (A i)] (root : I) (q : Option P.Index) :
    Fintype (P.RootCarrier root q) := by
  cases q with
  | none => exact inferInstanceAs (Fintype (A root))
  | some q => exact inferInstanceAs (Fintype (P.Carrier q))

noncomputable def rootOperation (root : I) :
    (q : Option P.Index) → (Fin r → P.RootCarrier root q) → P.RootCarrier root q
  | none => w root
  | some q => P.operation q

noncomputable def rootTupleHom (root : I) : OperationHom (Relations.productOperation w)
    (Relations.productOperation (P.rootOperation root)) where
  toFun row
    | none => row root
    | some q => P.tupleHom row q
  map_operation row := by
    funext q
    cases q with
    | none => rfl
    | some q => exact congrFun (P.tupleHom.map_operation row) q

def rootImageRelation (root : I) (R : Set (∀ i, A i)) :
    Set ((q : Option P.Index) → P.RootCarrier root q) := P.rootTupleHom root '' R

theorem rootImageRelation_closed (root : I) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R) :
    IsSubuniverse (Relations.productOperation (P.rootOperation root)) (P.rootImageRelation root R) :=
  (P.rootTupleHom root).image_isSubuniverse hR

theorem rootImageRelation_subdirect (root : I) {R : Set (∀ i, A i)} (hR : IsSubdirectRelation R) :
    IsSubdirectRelation (P.rootImageRelation root R) := by
  intro q a
  cases q with
  | none =>
      obtain ⟨row, hrow, hroot⟩ := hR root a
      exact ⟨P.rootTupleHom root row, ⟨row, hrow, rfl⟩, hroot⟩
  | some q =>
      obtain ⟨row, hrow, hcoord⟩ := hR q.1 a.out
      refine ⟨P.rootTupleHom root row, ⟨row, hrow, rfl⟩, ?_⟩
      change Quotient.mk (P.congruence q.1 q.2).setoid (row q.1) = a
      rw [hcoord]
      exact Quotient.out_eq a

def rootPinnedTuple (root : I) (a : A root) : (q : Option P.Index) → P.RootCarrier root q
  | none => a
  | some q => P.value q

theorem rootPinnedTuple_update (root : I) [DecidableEq (Option P.Index)] (a b : A root) :
    Function.update (P.rootPinnedTuple root a) none b = P.rootPinnedTuple root b := by
  funext q
  cases q with
  | none => exact Function.update_self _ _ _
  | some q => exact Function.update_of_ne (by intro h; cases h) _ _

end ImpDichotomy.CSP.AlgebraicReductions.PCFamilyPresentation

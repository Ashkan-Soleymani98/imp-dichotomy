import ImpDichotomy.CSP.CriticalDecomposition
import ImpDichotomy.Algebra.Absorption

/-!
# One coordinate versus the actual remaining coordinates

Coordinate charts are actual images of a relation, indexed by the
remaining coordinates. Their membership and compatibility statements
retain the original witnessing tuple. The full-deletion hypothesis means
that each proper coordinate-deletion projection is literally full.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {r : ℕ}

abbrev OtherIndex (i : I) := {j : I // j ≠ i}

def coordinateChart (R : Set (∀ i, A i)) (i : I) :
    Set (A i × ((j : OtherIndex i) → A j.val)) :=
  {p | ∃ row ∈ R, row i = p.1 ∧ ∀ j : OtherIndex i, row j.val = p.2 j}

theorem coordinateChart_mem_iff {R : Set (∀ i, A i)} (i : I) (row : ∀ i, A i) :
    (row i, fun j : OtherIndex i => row j.val) ∈ coordinateChart R i ↔ row ∈ R := by
  classical
  constructor
  · rintro ⟨other, hother, hi, hj⟩
    have heq : other = row := by
      funext j
      by_cases hji : j = i
      · subst j
        exact hi
      · exact hj ⟨j, hji⟩
    exact heq ▸ hother
  · exact fun h => ⟨row, h, rfl, fun _ => rfl⟩

theorem coordinateChart_compatible (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i : I) :
    CompatibleRelation (w i) (productOperation (fun j : OtherIndex i => w j.val))
      (coordinateChart R i) := by
  classical
  intro a b hab
  choose row hrow hfirst htail using hab
  exact ⟨productOperation w row, hR row hrow,
    congrArg (w i) (funext hfirst),
    fun j => congrArg (w j.val) (funext (fun n => htail n j))⟩

def HasFullDeletionProjections (R : Set (∀ i, A i)) : Prop :=
  ∀ i, deletionCylinder R i = Set.univ

theorem HasFullDeletionProjections.extend {R : Set (∀ i, A i)}
    (hR : HasFullDeletionProjections R) (i : I) (row : ∀ i, A i) :
    ∃ other ∈ R, ∀ j, j ≠ i → other j = row j := by
  have hmem : row ∈ deletionCylinder R i := (hR i).symm ▸ Set.mem_univ row
  exact hmem

/-- A chart reconstructs any specified pair of its coordinates. -/
theorem coordinateChart_of_row {R : Set (∀ i, A i)} {i : I}
    {row : ∀ i, A i} (hrow : row ∈ R) :
    (row i, fun j : OtherIndex i => row j.val) ∈ coordinateChart R i :=
  ⟨row, hrow, rfl, fun _ => rfl⟩

end ImpDichotomy.CSP.Relations

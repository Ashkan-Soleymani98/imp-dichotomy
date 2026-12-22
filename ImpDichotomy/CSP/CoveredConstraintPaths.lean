import ImpDichotomy.CSP.CanonicalConstraintCovers
import ImpDichotomy.CSP.ConnectedOptimalGrowth

/-!
# Actual simultaneous relation replacement and constraint paths

Relations are changed on the original indexed constraints, preserving all
variables, occurrences, argument lists, repeated scopes, and nullaries.
Every old path embeds in the replaced system when the relations enlarge.
Coherent tuples remain part of the path semantics.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m : ℕ} {P : System X A m}

/-- Replace precisely the relation tables; all constraint incidences are
retained definitionally. -/
def System.withRelations (P : System X A m)
    (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i))) : System X A m where
  constraint := fun j => (P.constraint j).withRelation (R j)

namespace ConstraintPath

def withRelations (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    {x y : X} (path : ConstraintPath P x y) : ConstraintPath (P.withRelations R) x y :=
  match path with
  | .nil x => .nil x
  | .step j i i' => ConstraintPath.step (P := P.withRelations R) j i i'
  | .transport e => .transport e
  | .append p q => .append (p.withRelations R) (q.withRelations R)

def ofWithRelations (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    {x y : X} (path : ConstraintPath (P.withRelations R) x y) : ConstraintPath P x y :=
  match path with
  | .nil x => .nil x
  | .step j i i' => ConstraintPath.step (P := P) j i i'
  | .transport e => .transport e
  | .append p q => .append (p.ofWithRelations R) (q.ofWithRelations R)

theorem withRelations_ofWithRelations
    (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    {x y : X} (path : ConstraintPath (P.withRelations R) x y) :
    (path.ofWithRelations R).withRelations R = path := by
  induction path with
  | nil => rfl
  | step => rfl
  | transport => rfl
  | append p q ihp ihq =>
      change ((p.ofWithRelations R).withRelations R).append
        ((q.ofWithRelations R).withRelations R) = p.append q
      rw [ihp, ihq]

theorem supports_withRelations (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (hR : ∀ j, (P.constraint j).relation ⊆ R j)
    {x y : X} (path : ConstraintPath P x y) {a : A x} {b : A y}
    (hab : path.Supports a b) : (path.withRelations R).Supports a b := by
  induction path with
  | nil => exact hab
  | transport => exact hab
  | step j i i' =>
      obtain ⟨t, ht, hcoh, hai, haj⟩ := hab
      exact ⟨t, hR j ht, hcoh, hai, haj⟩
  | append p q ihp ihq =>
      obtain ⟨c, hac, hcb⟩ := hab
      exact ⟨c, ihp hac, ihq hcb⟩

end ConstraintPath

namespace OccurrenceAt

def withRelations (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    {x : X} (p : OccurrenceAt P x) : OccurrenceAt (P.withRelations R) x :=
  ⟨⟨p.val.constraint, p.val.argument⟩, p.property⟩

def ofWithRelations (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    {x : X} (p : OccurrenceAt (P.withRelations R) x) : OccurrenceAt P x :=
  ⟨⟨p.val.constraint, p.val.argument⟩, p.property⟩

end OccurrenceAt

/-- Enlarging all actual constraint tables preserves path cycle
consistency, proved for every new path by retaining its original skeleton. -/
theorem System.pathCycleConsistent_withRelations
    (hcycle : P.IsPathCycleConsistent)
    (R : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (hR : ∀ j, (P.constraint j).relation ⊆ R j) :
    (P.withRelations R).IsPathCycleConsistent := by
  intro x a path
  have hs := (path.ofWithRelations R).supports_withRelations R hR
    (hcycle x a (path.ofWithRelations R))
  simpa only [ConstraintPath.withRelations_ofWithRelations] using hs

end ImpDichotomy.CSP.Heterogeneous

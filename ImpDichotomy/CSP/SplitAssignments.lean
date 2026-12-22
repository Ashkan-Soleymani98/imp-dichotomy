import ImpDichotomy.CSP.SplitVariableSystems
import ImpDichotomy.CSP.ConstraintForkSemantics

/-!
# Reading and merging actual split-variable assignments

Original constraints are satisfied by the selected-copy readback of an
actual split-system solution.  Every appended binary table holds on the
actual two split values.  Coordinate rectangularity proves the one-value
update step directly from the original constraint table.  These are the
concrete assignment operations in the first part of source 9.11.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

namespace Constraint

theorem satisfies_update_of_coordinateFork (c : Constraint X A) [DecidableEq c.Index]
    (hinj : Function.Injective c.scope) (hrect : Relations.IsRectangular c.relation)
    (a : ∀ x, A x) (i : c.Index) (b : A (c.scope i))
    (ha : c.Satisfies a) (hfork : (a (c.scope i), b) ∈ Relations.coordinateFork c.relation i) :
    c.Satisfies (Function.update a (c.scope i) b) := by
  change (fun j => Function.update a (c.scope i) b (c.scope j)) ∈ c.relation
  rw [c.scopeTuple_update hinj]
  exact hrect i (fun j => a (c.scope j)) ha b hfork

theorem satisfies_update_of_not_occurs (c : Constraint X A) (a : ∀ x, A x) {x : X} (b : A x)
    (hnot : x ∉ c.scopeVariables) (ha : c.Satisfies a) : c.Satisfies (Function.update a x b) := by
  apply (c.satisfies_congr_on_scope (a := a) (b := Function.update a x b) ?_).mp ha
  intro i
  have hne : c.scope i ≠ x := fun h => hnot ⟨i, h⟩
  exact (Function.update_of_ne hne _ _).symm

end Constraint

namespace ForkData

variable {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

/-- The update uses the actual original rectangular coordinate, after
transporting an actual occurrence to the physical variable. -/
theorem update_at_occurrence {x : X} (p : OccurrenceAt P x)
    (hinj : Function.Injective (P.constraint p.val.constraint).scope)
    (a : ∀ y, A y) (b : A x) (ha : (P.constraint p.val.constraint).Satisfies a)
    (hfork : (F.congruenceAt p).setoid.r (a x) b) :
    (P.constraint p.val.constraint).Satisfies (Function.update a x b) := by
  rcases p with ⟨o, ho⟩
  cases ho
  exact (P.constraint o.constraint).satisfies_update_of_coordinateFork hinj
    (F.rectangular o.constraint) a o.argument b ha hfork

end ForkData

namespace SplitVariable

def readAssignment (selected : X) (side : Fin 2)
    (a : ∀ y : Variable selected, A (parent selected y)) : ∀ x, A x :=
  Constraint.renameAssignment (parent selected) (rename selected side) (parent_rename selected side) a

@[simp] theorem readAssignment_selected (selected : X) (side : Fin 2)
    (a : ∀ y : Variable selected, A (parent selected y)) :
    readAssignment selected side a selected = a (.inl side) := by
  change castValue (A := A) (congrArg (parent selected) (rename_selected selected side))
    (a (rename selected side selected)) = a (.inl side)
  rw [castValue_comp]
  exact castValue_assignment (rename_selected selected side) a

@[simp] theorem readAssignment_other (selected : X) (side : Fin 2)
    (a : ∀ y : Variable selected, A (parent selected y)) {x : X} (hx : x ≠ selected) :
    readAssignment selected side a x = a (.inr ⟨x, hx⟩) := by
  change castValue (A := A) (congrArg (parent selected) (rename_other selected side hx))
    (a (rename selected side x)) = a (.inr ⟨x, hx⟩)
  rw [castValue_comp]
  exact castValue_assignment (rename_other selected side hx) a

theorem readAssignment_update_eq (selected : X) (s t : Fin 2)
    (a : ∀ y : Variable selected, A (parent selected y)) (b : A selected) :
    Function.update (readAssignment selected s a) selected b =
      Function.update (readAssignment selected t a) selected b := by
  funext x
  by_cases hx : x = selected
  · subst x
    simp only [Function.update_self]
  · rw [Function.update_of_ne hx, Function.update_of_ne hx,
      readAssignment_other selected s a hx, readAssignment_other selected t a hx]

theorem original_satisfied_of_solution (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected)))
    {a : ∀ y : Variable selected, A (parent selected y)}
    (ha : a ∈ (system P selected side pairs).Solutions) (j : Fin m) :
    (P.constraint j).Satisfies (readAssignment selected (side j) a) := by
  have h := ha (Fin.castAdd pairs.length j)
  rw [system_constraint_original] at h
  exact (Constraint.renamed_satisfies_iff _ _ _ _ _).mp h

theorem pair_mem_of_solution (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected)))
    {a : ∀ y : Variable selected, A (parent selected y)}
    (ha : a ∈ (system P selected side pairs).Solutions)
    {R : Set (A selected × A selected)} (hR : R ∈ pairs) :
    (a (.inl (0 : Fin 2)), a (.inl (1 : Fin 2))) ∈ R := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hR
  have h := ha (Fin.natAdd m j)
  rw [system_constraint_pair] at h
  change (a (.inl (0 : Fin 2)), a (.inl (1 : Fin 2))) ∈ pairs.get j at h
  exact hj ▸ h

end SplitVariable
end ImpDichotomy.CSP.Heterogeneous

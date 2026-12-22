import ImpDichotomy.CSP.CrucialConnectedness

/-!
# Typed renaming of actual heterogeneous constraint variables

A displayed parent map and its right inverse rename a concrete constraint
without changing its finite argument indices.  The table is transported
by the actual equalities of carrier variables.  Renaming preserves the
actual predicate, compatibility, and exact parent-image scope; it is not
an abstract renaming-correctness assumption.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {k : ℕ}

theorem castValue_operation (w : ∀ x, (Fin k → A x) → A x) {x y : X}
    (e : x = y) (a : Fin k → A x) :
    castValue e (w x a) = w y (fun q => castValue e (a q)) := by cases e; rfl

namespace Constraint

def renameVariables (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) : Constraint Y (fun y => A (parent y)) where
  Index := c.Index
  enumeration := c.enumeration
  scope := fun i => rename (c.scope i)
  relation := {t | (fun i => castValue (hparent (c.scope i)) (t i)) ∈ c.relation}

def renameAssignment (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (a : ∀ y, A (parent y)) : ∀ x, A x := fun x => castValue (hparent x) (a (rename x))

@[simp] theorem renamed_satisfies_iff (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) (a : ∀ y, A (parent y)) :
    (c.renameVariables parent rename hparent).Satisfies a ↔
      c.Satisfies (renameAssignment parent rename hparent a) := Iff.rfl

@[simp] theorem renamed_pullback_satisfies_iff (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) (a : ∀ x, A x) :
    (c.renameVariables parent rename hparent).Satisfies (fun y => a (parent y)) ↔ c.Satisfies a := by
  rw [renamed_satisfies_iff]
  have heq : renameAssignment parent rename hparent (fun y => a (parent y)) = a := by
    funext x
    exact castValue_assignment (hparent x) a
  rw [heq]

theorem renamed_compatible (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) (w : ∀ x, (Fin k → A x) → A x)
    (hc : c.Compatible w) :
    (c.renameVariables parent rename hparent).Compatible (fun y => w (parent y)) := by
  intro rows hrows
  change (fun i => castValue (hparent (c.scope i))
    (w (parent (rename (c.scope i))) (fun q => rows q i))) ∈ c.relation
  have h := hc (fun q i => castValue (hparent (c.scope i)) (rows q i)) hrows
  convert h using 1
  funext i
  exact castValue_operation w (hparent (c.scope i)) _

theorem renamed_parent_scope_eq (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) :
    ((c.renameVariables parent rename hparent).pushForward parent).scope = c.scope :=
  funext (fun i => hparent (c.scope i))

theorem renamed_parent_predicate_eq (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) :
    ((c.renameVariables parent rename hparent).pushForward parent).predicate = c.predicate := by
  ext a
  exact c.renamed_pullback_satisfies_iff parent rename hparent a

theorem renamed_parent_weakerEquivalent (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) :
    ((c.renameVariables parent rename hparent).pushForward parent).WeakerOrEquivalent c := by
  constructor
  · change Set.range (fun i => parent (rename (c.scope i))) ⊆ Set.range c.scope
    rintro x ⟨i, hi⟩
    exact ⟨i, (hparent (c.scope i)).symm.trans hi⟩
  · rw [c.renamed_parent_predicate_eq]

end Constraint
end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# Lifting parent-image equivalence back to an actual renamed constraint

When a copied constraint uses only one specified section of its parent
map, readback preserves its actual tuple.  Equality of parent-image
predicates then gives equality of the original copied predicates.  Scope
inclusion in a concrete renamed constraint supplies the section property,
including empty and repeated argument scopes.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X Y : Type} {A : X → Type}

theorem scope_retract_of_weakening (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x)
    (c : Constraint Y (fun y => A (parent y))) (d : Constraint X A)
    (hweak : c.WeakerOrEquivalent (d.renameVariables parent rename hparent)) :
    ∀ i, rename (parent (c.scope i)) = c.scope i := by
  intro i
  obtain ⟨j, hj⟩ := hweak.1 ⟨i, rfl⟩
  change rename (d.scope j) = c.scope i at hj
  rw [← hj, hparent]

theorem satisfies_retract (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x)
    (c : Constraint Y (fun y => A (parent y)))
    (hscope : ∀ i, rename (parent (c.scope i)) = c.scope i)
    (a : ∀ y, A (parent y)) :
    (c.pushForward parent).Satisfies (renameAssignment parent rename hparent a) ↔ c.Satisfies a := by
  have htuple : (fun i => renameAssignment parent rename hparent a (parent (c.scope i))) =
      fun i => a (c.scope i) := by
    funext i
    change castValue (A := A) (congrArg parent (hscope i)) (a (rename (parent (c.scope i)))) = a (c.scope i)
    rw [castValue_comp]
    exact castValue_assignment (hscope i) a
  change (fun i => renameAssignment parent rename hparent a (parent (c.scope i))) ∈ c.relation ↔ _
  rw [htuple]
  rfl

theorem equivalent_renamed_of_parent_equivalent (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x)
    (c : Constraint Y (fun y => A (parent y))) (d : Constraint X A)
    (hweak : c.WeakerOrEquivalent (d.renameVariables parent rename hparent))
    (heq : (c.pushForward parent).SemanticallyEquivalent d) :
    c.SemanticallyEquivalent (d.renameVariables parent rename hparent) := by
  ext a
  change c.Satisfies a ↔ (d.renameVariables parent rename hparent).Satisfies a
  rw [renamed_satisfies_iff]
  have h := Eq.to_iff (congrArg (fun R => renameAssignment parent rename hparent a ∈ R) heq)
  exact (c.satisfies_retract parent rename hparent (c.scope_retract_of_weakening parent rename hparent d hweak) a).symm.trans h

end ImpDichotomy.CSP.Heterogeneous.Constraint

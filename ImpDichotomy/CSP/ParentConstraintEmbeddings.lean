import ImpDichotomy.CSP.NativeEmbeddedConstraints
import ImpDichotomy.CSP.ConstraintSemantics

/-!
# Copied constraints retain their actual original-parent alternatives

The actual scope and typed predicate are transported along displayed
parent equalities. Canonical carrier casts satisfy the required readback
identity for every original assignment. This includes both distinct-parent
weakening clauses and single-parent reflexive clauses.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y Z : Type} {A : X → Type} {m : ℕ}

namespace Constraint

abbrev ExpandedAlternative (P : System X A m) (parent : Y → X)
    (c : Constraint Y (fun y => A (parent y))) : Prop :=
  (Function.Injective (c.pushForward parent).scope ∧
    ∃ r : Fin m,(c.pushForward parent).WeakerOrEquivalent (P.constraint r)) ∨
  ((∀ i i',parent (c.scope i)=parent (c.scope i')) ∧
    ∀ a : ∀ x,A x,(c.pushForward parent).Satisfies a)

theorem mapVariables_pushForward_predicate
    {p : Y → X} {q : Z → X} (c : Constraint Y (fun y => A (p y)))
    (f : Y → Z) (e : ∀ y,A (p y)≃A (q (f y)))
    (hread : ∀ a : ∀ x,A x,∀ y,(e y).symm (a (q (f y)))=a (p y)) :
    ((c.mapVariables f e).pushForward q).predicate=(c.pushForward p).predicate := by
  ext a
  change c.Satisfies (fun y => (e y).symm (a (q (f y)))) ↔ c.Satisfies (fun y => a (p y))
  have heq : (fun y => (e y).symm (a (q (f y))))=(fun y => a (p y)) := funext (hread a)
  rw [heq]

theorem mapVariables_expandedAlternative
    {p : Y → X} {q : Z → X} (c : Constraint Y (fun y => A (p y)))
    (f : Y → Z) (e : ∀ y,A (p y)≃A (q (f y)))
    (hparent : ∀ y,q (f y)=p y)
    (hread : ∀ a : ∀ x,A x,∀ y,(e y).symm (a (q (f y)))=a (p y))
    (P : System X A m) (hsource : c.ExpandedAlternative P p) :
    (c.mapVariables f e).ExpandedAlternative P q := by
  have hscope : ((c.mapVariables f e).pushForward q).scope=(c.pushForward p).scope :=
    funext (fun i => hparent (c.scope i))
  have hpred := c.mapVariables_pushForward_predicate f e hread
  rcases hsource with ⟨hinj,r,hweak⟩ | ⟨hsingle,href⟩
  · refine Or.inl ⟨hscope.symm ▸ hinj,r,?_,?_⟩
    · change Set.range ((c.mapVariables f e).pushForward q).scope⊆_
      rw [hscope]
      exact hweak.1
    · rw [hpred]
      exact hweak.2
  · refine Or.inr ⟨?_,?_⟩
    · intro i j
      exact (hparent (c.scope i)).trans ((hsingle i j).trans (hparent (c.scope j)).symm)
    · intro a
      change a∈((c.mapVariables f e).pushForward q).predicate
      rw [hpred]
      exact href a

def parentCastEquiv {p : Y → X} {q : Z → X} (f : Y → Z)
    (hparent : ∀ y,q (f y)=p y) (y : Y) : A (p y)≃A (q (f y)) :=
  Equiv.cast (congrArg A (hparent y).symm)

theorem parentCastEquiv_readback {p : Y → X} {q : Z → X} (f : Y → Z)
    (hparent : ∀ y,q (f y)=p y) (a : ∀ x,A x) (y : Y) :
    (parentCastEquiv (A := A) f hparent y).symm (a (q (f y)))=a (p y) := by
  have h := castValue_assignment (hparent y) a
  exact h

end Constraint

def System.mapParentVariables {l : ℕ} {p : Y → X} {q : Z → X}
    (Q : System Y (fun y => A (p y)) l) (f : Y → Z) (hparent : ∀ y,q (f y)=p y) :
    System Z (fun z => A (q z)) l where
  constraint j := (Q.constraint j).mapVariables f (Constraint.parentCastEquiv f hparent)

theorem ExpandedCovering.mapParentVariables {l : ℕ} {p : Y → X} {q : Z → X}
    {P : System X A m} {Q : System Y (fun y => A (p y)) l}
    (hQ : ExpandedCovering P p Q) (f : Y → Z) (hparent : ∀ y,q (f y)=p y) :
    ExpandedCovering P q (Q.mapParentVariables f hparent) := by
  constructor
  intro j
  exact (Q.constraint j).mapVariables_expandedAlternative f (Constraint.parentCastEquiv f hparent)
    hparent (Constraint.parentCastEquiv_readback f hparent) P (hQ.constraint j)

end ImpDichotomy.CSP.Heterogeneous

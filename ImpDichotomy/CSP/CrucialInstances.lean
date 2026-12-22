import ImpDichotomy.CSP.ConstraintSemantics

/-!
# Crucial constraints and actual expanded-covering occurrence

Cruciality uses the source's actual replacement by the conjunction of all
compatible strictly weaker constraints.  A weak solution respects the
specified smaller domains.  Source 8.24 is proved first in exact semantic
form: an unsatisfiable expanded covering must contain a constraint whose
parent image has the selected original predicate.  No occurrence or
extension principle is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {m l k : ℕ}

/-- Restriction is imposed on every original variable, so unused variables
with empty domains are not silently removed. -/
def System.restrictedSolutions (P : System X A m) (D : ∀ x, Set (A x)) : Set (∀ x, A x) :=
  {a | a ∈ P.Solutions ∧ ∀ x, a x ∈ D x}

/-- The actual conjunction of all compatible strict weakenings; dummy
variables are allowed here because dropping them leaves its predicate
unchanged. -/
def Constraint.allWeaker (c : Constraint X A) (w : ∀ x, (Fin k → A x) → A x) :
    Set (∀ x, A x) :=
  {a | ∀ d : Constraint X A, d.Compatible w → d.WeakerThan c → d.Satisfies a}

/-- The finite original constraints except for the selected one, conjoined
with its actual weaker-constraint conjunction. -/
def System.solutionsAfterWeakening (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) (selected : Fin m) : Set (∀ x, A x) :=
  {a | (∀ j : Fin m, j ≠ selected → (P.constraint j).Satisfies a) ∧
    a ∈ (P.constraint selected).allWeaker w}

structure System.IsCrucialConstraint (P : System X A m)
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    (w : ∀ x, (Fin k → A x) → A x) (D : ∀ x, Set (A x)) (selected : Fin m) : Prop where
  no_dummy : Relations.NoDummy (P.constraint selected).relation
  unsatisfiable : P.restrictedSolutions D = ∅
  weakened_solution : ∃ a : ∀ x, A x, a ∈ P.solutionsAfterWeakening w selected ∧ ∀ x, a x ∈ D x

structure System.IsCrucial (P : System X A m)
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    (w : ∀ x, (Fin k → A x) → A x) (D : ∀ x, Set (A x)) : Prop where
  nonempty : Nonempty (Fin m)
  constraint : ∀ j : Fin m, P.IsCrucialConstraint w D j

/-- The selected original predicate occurs semantically in every actual
expanded covering which is still unsatisfiable in the pulled-back domains.
This is the substantive implication in source 8.24. -/
theorem System.IsCrucialConstraint.exists_equivalent_parent_constraint
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index] {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)}
    {selected : Fin m} (hcr : P.IsCrucialConstraint w D selected)
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    (hcover : ExpandedCovering P parent Q)
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (parent y)))
    (hunsat : Q.restrictedSolutions (fun y => D (parent y)) = ∅) :
    ∃ j : Fin l, Function.Injective (Q.constraint j |>.pushForward parent |>.scope) ∧
      (Q.constraint j |>.pushForward parent).WeakerOrEquivalent (P.constraint selected) ∧
      (Q.constraint j |>.pushForward parent).SemanticallyEquivalent (P.constraint selected) := by
  classical
  by_contra hnone
  obtain ⟨a, ⟨haOld, haWeaker⟩, haD⟩ := hcr.weakened_solution
  have hsol : (fun y => a (parent y)) ∈ Q.Solutions := by
    intro j
    rcases hcover.constraint j with ⟨hQinj, r, hweak⟩ | ⟨_, href⟩
    · by_cases hr : r = selected
      · subst r
        apply haWeaker ((Q.constraint j).pushForward parent)
          ((Q.constraint j).pushForward_compatible parent w (hcompatible j))
        refine ⟨hweak, ?_⟩
        intro hreverse
        exact hnone ⟨j, hQinj, hweak, Set.Subset.antisymm hreverse hweak.2⟩
      · exact hweak.2 (haOld r hr)
    · exact href a
  have hm : (fun y => a (parent y)) ∈ Q.restrictedSolutions (fun y => D (parent y)) :=
    ⟨hsol, fun y => haD (parent y)⟩
  exact (Eq.to_iff (congrArg (fun S => (fun y => a (parent y)) ∈ S) hunsat)).mp hm

/-- A crucial instance supplies the parent-image conclusion for every
original constraint, with an actual finite constraint index as witness. -/
theorem System.IsCrucial.every_constraint_occurs_semantically
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index] {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)}
    (hcr : P.IsCrucial w D)
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    (hcover : ExpandedCovering P parent Q)
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (parent y)))
    (hunsat : Q.restrictedSolutions (fun y => D (parent y)) = ∅)
    (selected : Fin m) :
    ∃ j : Fin l, Function.Injective (Q.constraint j |>.pushForward parent |>.scope) ∧
      (Q.constraint j |>.pushForward parent).WeakerOrEquivalent (P.constraint selected) ∧
      (Q.constraint j |>.pushForward parent).SemanticallyEquivalent (P.constraint selected) :=
  (hcr.constraint selected).exists_equivalent_parent_constraint hcover hcompatible hunsat

end ImpDichotomy.CSP.Heterogeneous

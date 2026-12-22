import ImpDichotomy.CSP.CrucialInstances

/-! # Cruciality under literal constraint-predicate equivalence

Equivalent constraints must retain the same actual scope variables.
Every strict weakening of the new selected constraint is then a strict
weakening of the old one. The supplied new no-dummy certificate concerns
its own actual argument tuple relation.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m r : ℕ} {P Q : System X A m}
    [∀ j, DecidableEq (P.constraint j).Index] [∀ j, DecidableEq (Q.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)}

theorem System.solutions_eq_of_predicates
    (hpred : ∀ j, (Q.constraint j).predicate=(P.constraint j).predicate) : Q.Solutions=P.Solutions := by
  ext a
  constructor
  · intro h j
    exact (Eq.to_iff (congrArg (fun R => a∈R) (hpred j))).mp (h j)
  · intro h j
    exact (Eq.to_iff (congrArg (fun R => a∈R) (hpred j))).mpr (h j)

theorem System.IsCrucialConstraint.of_equivalent_constraints {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected)
    (hscope : ∀ j, (Q.constraint j).scopeVariables=(P.constraint j).scopeVariables)
    (hpred : ∀ j, (Q.constraint j).predicate=(P.constraint j).predicate)
    (hno : NoDummy (Q.constraint selected).relation) : Q.IsCrucialConstraint w D selected := by
  refine ⟨hno,?_,?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hold : a∈P.restrictedSolutions D :=
      ⟨(Eq.to_iff (congrArg (fun R => a∈R) (System.solutions_eq_of_predicates hpred))).mp ha.1,ha.2⟩
    rw [hcr.unsatisfiable] at hold
    exact hold
  · obtain ⟨a,ha,haD⟩ := hcr.weakened_solution
    refine ⟨a,⟨?_,?_⟩,haD⟩
    · intro j hj
      exact (Eq.to_iff (congrArg (fun R => a∈R) (hpred j))).mpr (ha.1 j hj)
    · intro c hc hweak
      have hold : c.WeakerThan (P.constraint selected) := by
        simpa only [Constraint.WeakerThan,Constraint.WeakerOrEquivalent,hscope selected,hpred selected] using hweak
      exact ha.2 c hc hold

theorem System.IsCrucial.of_equivalent_constraints
    (hcr : P.IsCrucial w D)
    (hscope : ∀ j, (Q.constraint j).scopeVariables=(P.constraint j).scopeVariables)
    (hpred : ∀ j, (Q.constraint j).predicate=(P.constraint j).predicate)
    (hno : ∀ j, NoDummy (Q.constraint j).relation) : Q.IsCrucial w D :=
  ⟨hcr.nonempty,fun j => (hcr.constraint j).of_equivalent_constraints hscope hpred (hno j)⟩

end ImpDichotomy.CSP.Heterogeneous

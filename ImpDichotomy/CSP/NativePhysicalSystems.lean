import ImpDichotomy.CSP.NativePhysicalTupleEquivalences
import ImpDichotomy.CSP.EquivalentConstraintCruciality
import ImpDichotomy.CSP.NormalizedSystems

/-! # Native physical systems preserve actual predicates and cruciality -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {m r : ℕ}

def Constraint.physicalConstraint (c : Constraint X (fun x => (A x : Set D))) :
    Constraint X (fun x => (A x : Set D)) :=
  Constraint.onVariables c.physicalScope c.typedPhysicalRelation

theorem Constraint.physicalConstraint_scopeVariables
    (c : Constraint X (fun x => (A x : Set D))) :
    c.physicalConstraint.scopeVariables=c.scopeVariables := by
  ext x
  constructor
  · rintro ⟨q,hqx⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp q.property
    exact ⟨i,hi.trans hqx⟩
  · rintro ⟨i,rfl⟩
    exact ⟨c.physicalVariable i,rfl⟩

theorem Constraint.physicalConstraint_predicate
    (c : Constraint X (fun x => (A x : Set D))) :
    c.physicalConstraint.predicate=c.predicate := by
  ext a
  exact c.toScoped_satisfies_assignment_iff a

def System.physicalSystem (P : System X (fun x => (A x : Set D)) m) :
    System X (fun x => (A x : Set D)) m := ⟨fun j => (P.constraint j).physicalConstraint⟩

instance System.physicalSystem_indexDecidableEq
    (P : System X (fun x => (A x : Set D)) m) (j : Fin m) :
    DecidableEq (P.physicalSystem.constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraint j).physicalScope)

theorem System.IsCrucial.physicalSystem
    {P : System X (fun x => (A x : Set D)) m}
    [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → (A x : Set D)) → (A x : Set D)} {E : ∀ x, Set (A x : Set D)}
    (hcr : P.IsCrucial w E) (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    P.physicalSystem.IsCrucial w E := by
  apply hcr.of_equivalent_constraints
    (fun j => (P.constraint j).physicalConstraint_scopeVariables)
    (fun j => (P.constraint j).physicalConstraint_predicate)
  intro j
  exact (P.constraint j).NoDummy_typedPhysicalRelation (hinj j) (hcr.constraint j).no_dummy

end ImpDichotomy.CSP.Heterogeneous

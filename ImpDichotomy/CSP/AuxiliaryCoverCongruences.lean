import ImpDichotomy.CSP.AuxiliaryCoverTableStability
import ImpDichotomy.CSP.TransportedCongruencePairs

/-! # The actual copied-cover congruences and source 8.23 table fields -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D} {A : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance auxCongruenceCoverIndex (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (t : Fin C.problem.constraints.length) :
    DecidableEq ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index :=
  inferInstanceAs (DecidableEq (Fin ((auxiliaryBody F root hk hcycle r i).namedLanguage.arity
    (C.problem.constraints.get t).symbol)))

noncomputable def auxiliaryCoverCongruence (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x : auxiliaryFreeNames F root)
    (c : OperationCongruence (A.operation (gadgetParent F root hk hcycle r i x.val))) :
    OperationCongruence (A.operation (gadgetParent F root hk hcycle r i (C.parent (C.free x)))) :=
  transportCongruence (w := fun z => A.operation (gadgetParent F root hk hcycle r i z))
    (C.parent_free x).symm c

theorem auxiliaryCoverCongruence_irreducible (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x : auxiliaryFreeNames F root)
    (c : OperationCongruence (A.operation (gadgetParent F root hk hcycle r i x.val)))
    (hc : IsIrreducibleCongruence c) :
    IsIrreducibleCongruence (auxiliaryCoverCongruence F root hk hcycle r i C x c) :=
  transportCongruence_irreducible (C.parent_free x).symm hc

theorem auxiliaryCoverCongruence_table_stable (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x : auxiliaryFreeNames F root)
    (c : OperationCongruence (A.operation (gadgetParent F root hk hcycle r i x.val)))
    (hstable : AuxiliaryCoverTableStable F root hk hcycle r i C x (congruencePairs c)) :
    ∀ t, ∀ q : ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index,
      ∀ e : ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).scope q=C.free x,
        StableAt ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).relation q
          {p | (castValue (A := fun y => (A.domains (gadgetParent F root hk hcycle r i (C.parent y)) : Set D)) e p.1,
            castValue (A := fun y => (A.domains (gadgetParent F root hk hcycle r i (C.parent y)) : Set D)) e p.2) ∈
              congruencePairs (auxiliaryCoverCongruence F root hk hcycle r i C x c)} := by
  intro t q e row hrow b hab
  apply hstable t q e row hrow b
  have hp := (transportCongruence_pairs_iff
    (w := fun z => A.operation (gadgetParent F root hk hcycle r i z)) (C.parent_free x).symm c _ _).mp hab
  change (castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      ((congrArg C.parent e).trans (C.parent_free x)) (row q),
    castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      ((congrArg C.parent e).trans (C.parent_free x)) b) ∈ congruencePairs c
  rw [castValue_parent_trans (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    C.parent e (C.parent_free x),
    castValue_parent_trans (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      C.parent e (C.parent_free x)] at hp
  exact hp

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

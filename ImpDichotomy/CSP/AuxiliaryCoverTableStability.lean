import ImpDichotomy.CSP.AuxiliaryCoordinateStability
import ImpDichotomy.CSP.NamedCopiedTableStability
import ImpDichotomy.CSP.CollapsedAuxiliaryCorners

/-!
# Literal occurrence stability in the actual copied auxiliary covers

The original native Υ tables, their numbered finite-language encoding,
every parent-labelled copied presentation and its actual ambient-domain
restriction are connected here.  Both selected coordinates are the
physical source names u₂ and y_j, not arbitrary supplied stable names.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D} {A : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

abbrev AuxiliaryPresentation (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :=
  Presentation (auxiliaryBody F root hk hcycle r i).namedInstance
    (fun z : auxiliaryFreeNames F root => z.val)

noncomputable local instance auxCoverBodyDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (s : Fin (bodyIndices F root hk hcycle r i).length) :
    DecidableEq ((auxiliaryBody F root hk hcycle r i).constraint s).Index := Classical.decEq _

noncomputable local instance auxCoverIndexDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (t : Fin C.problem.constraints.length) :
    DecidableEq ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index :=
  inferInstanceAs (DecidableEq (Fin ((auxiliaryBody F root hk hcycle r i).namedLanguage.arity
    (C.problem.constraints.get t).symbol)))

def AuxiliaryCoverTableStable (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x : auxiliaryFreeNames F root)
    (σ : Set (↥(A.domains (gadgetParent F root hk hcycle r i x.val) : Set D) ×
      ↥(A.domains (gadgetParent F root hk hcycle r i x.val) : Set D))) : Prop :=
  ∀ t, ∀ q : ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index,
    ∀ e : ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).scope q=C.free x,
      StableAt ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).relation q
        {p | (castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
            ((congrArg C.parent e).trans (C.parent_free x)) p.1,
          castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
            ((congrArg C.parent e).trans (C.parent_free x)) p.2) ∈ σ}

theorem auxiliaryCover_table_stable_of_original (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x : auxiliaryFreeNames F root)
    (σ : Set (↥(A.domains (gadgetParent F root hk hcycle r i x.val) : Set D) ×
      ↥(A.domains (gadgetParent F root hk hcycle r i x.val) : Set D)))
    (hsource : ∀ s, ∀ q : ((auxiliaryBody F root hk hcycle r i).constraint s).Index,
      ∀ e : ((auxiliaryBody F root hk hcycle r i).constraint s).scope q=x.val,
        StableAt ((auxiliaryBody F root hk hcycle r i).constraint s).relation q
          {p | (castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D)) e p.1,
            castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D)) e p.2) ∈ σ}) :
    AuxiliaryCoverTableStable F root hk hcycle r i C x σ := by
  intro t q e
  exact C.domainSystem_occurrence_stable
    (fun z => A.domains (gadgetParent F root hk hcycle r i z)) x σ
    ((auxiliaryBody F root hk hcycle r i).named_occurrence_stable x.val σ hsource) t q e

set_option maxHeartbeats 800000 in
theorem auxiliaryCover_table_stable_u2 (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (hinj : ∀ s, Function.Injective (P.constraint s).scope)
    (seed : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D)) :
    AuxiliaryCoverTableStable F root hk hcycle r i C (auxiliaryU2 F root)
      (congruencePairs (selectedFork F root hk hcycle r i)) := by
  apply auxiliaryCover_table_stable_of_original
  exact auxiliaryBody_table_stable_u2 F root hk hcycle r i hinj seed

set_option maxHeartbeats 800000 in
theorem auxiliaryCover_table_stable_auxiliary (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (j : Fin (F.outsideRecords root).length)
    (hinj : ∀ s, Function.Injective (P.constraint s).scope)
    (seed : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D)) :
    AuxiliaryCoverTableStable F root hk hcycle r i C (auxiliaryCoordinate F root j)
      (congruencePairs ((F.outsideRecords root).get j).2) := by
  apply auxiliaryCover_table_stable_of_original
  exact auxiliaryBody_table_stable_auxiliary F root hk hcycle r i j hinj seed

theorem auxiliaryCover_scope_injective (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (hinj : ∀ s, Function.Injective (P.constraint s).scope) :
    ∀ t, Function.Injective ((C.domainSystem
      (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).scope :=
  C.domainSystem_scope_injective _ ((auxiliaryBody F root hk hcycle r i).named_scope_injective
    (auxiliaryBody_scope_injective F root hk hcycle r i hinj))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

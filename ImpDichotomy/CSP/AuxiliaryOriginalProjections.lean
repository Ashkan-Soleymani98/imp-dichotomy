import ImpDichotomy.CSP.AuxiliaryCoverTableStability
import ImpDichotomy.CSP.CollapsedAuxiliaryBodies

/-!
# Actual original-component projections inside auxiliary copied covers

Every original component solution pulls back to Υ and then to every
actual copied presentation of Υ. Thus the source projection inclusion in
line 2333 is supplied by concrete assignments, with no projection or
gluing principle assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q,DecidableEq (P.constraint q).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem component_projection_subset_auxiliaryBody (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (F.outsideRecords root).length) :
    binaryProjection (F.componentSystem root).Solutions
      (parent F root ((selectedConstraint F root hk hcycle r).scope i))
      ((F.outsideRecords root).get j).1.val ⊆
    binaryProjection (auxiliaryBody F root hk hcycle r i).Solutions
      (.inr 2) (.inl (.inr (.inr j))) := by
  rintro p ⟨a,ha,hleft,hright⟩
  exact ⟨fun z => a (gadgetParent F root hk hcycle r i z),
    auxiliaryBody_pullback_component_solution F root hk hcycle r i a ha,hleft,hright⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D} {A : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

theorem component_solution_pullback_auxiliaryCover (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (a : ∀ x,(A.domains x : Set D)) (ha : a ∈ (F.componentSystem root).Solutions) :
    (fun y => a (gadgetParent F root hk hcycle r i (C.parent y))) ∈
      (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions := by
  apply (C.domainSystem_solution_iff _ _).mpr
  apply C.solution_pullback (a := fun z => (a (gadgetParent F root hk hcycle r i z)).val)
  exact ((auxiliaryBody F root hk hcycle r i).namedInstance_solution_iff _).mpr
    (auxiliaryBody_pullback_component_solution F root hk hcycle r i a ha)

def auxiliaryCoverParentProjection (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x y : auxiliaryFreeNames F root) :
    Set (↥(A.domains (gadgetParent F root hk hcycle r i x.val) : Set D) ×
      ↥(A.domains (gadgetParent F root hk hcycle r i y.val) : Set D)) :=
  {p | ∃ a ∈ (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions,
    castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      (C.parent_free x) (a (C.free x))=p.1 ∧
    castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      (C.parent_free y) (a (C.free y))=p.2}

theorem component_projection_subset_auxiliaryCover (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (j : Fin (F.outsideRecords root).length) :
    binaryProjection (F.componentSystem root).Solutions
      (parent F root ((selectedConstraint F root hk hcycle r).scope i))
      ((F.outsideRecords root).get j).1.val ⊆
        auxiliaryCoverParentProjection F root hk hcycle r i C (auxiliaryU2 F root) (auxiliaryCoordinate F root j) := by
  rintro p ⟨a,ha,hleft,hright⟩
  refine ⟨fun y => a (gadgetParent F root hk hcycle r i (C.parent y)),
    component_solution_pullback_auxiliaryCover F root hk hcycle r i C a ha,?_,?_⟩
  · exact (castValue_assignment (C.parent_free (auxiliaryU2 F root))
      (fun z => a (gadgetParent F root hk hcycle r i z))).trans hleft
  · exact (castValue_assignment (C.parent_free (auxiliaryCoordinate F root j))
      (fun z => a (gadgetParent F root hk hcycle r i z))).trans hright

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

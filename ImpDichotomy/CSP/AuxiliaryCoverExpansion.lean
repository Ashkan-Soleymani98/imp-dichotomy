import ImpDichotomy.CSP.NativeCopiedCoverExpansion
import ImpDichotomy.CSP.AuxiliaryCoverTableStability

/-!
# Actual original parent maps for the T3 auxiliary copied covers

The copied body expands the literal selected auxiliary subsystem, which
itself expands the original instance. Every original variable is retained
among the free old names, even when unused, so the composed parent is
onto. This preserves proper source strategy steps and their profile rank.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D} {A : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

theorem auxiliaryBackground_expanded_original (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) :
    ExpandedCovering P (gadgetParent F root hk hcycle r i)
      (auxiliaryBackground F root hk hcycle r i) := by
  constructor
  intro j
  exact (selectedBridgeGadget_expanded_original F root hk hcycle r i hinj).constraint
    ((backgroundIndices F root hk hcycle r i).get j)

theorem auxiliaryCover_expanded_original (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) :
    ExpandedCovering P (fun y => gadgetParent F root hk hcycle r i (C.parent y))
      (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))) :=
  (auxiliaryBody_expanded_original F root hk hcycle r i hinj).trans
    (C.domainSystem_expanded (auxiliaryBody_scope_injective F root hk hcycle r i hinj))

def auxiliaryOldFreeName (root : Fin m) (x : X) : auxiliaryFreeNames F root :=
  ⟨.inl (.inl x),(mem_auxiliaryFreeNames_iff F root _).mpr (fun h => h.elim)⟩

@[simp] theorem gadgetParent_auxiliaryOldFreeName (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) (x : X) :
    gadgetParent F root hk hcycle r i (auxiliaryOldFreeName F root x).val=x := rfl

theorem auxiliaryFreeParent_surjective (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    Function.Surjective (fun z : auxiliaryFreeNames F root =>
      gadgetParent F root hk hcycle r i z.val) :=
  fun x => ⟨auxiliaryOldFreeName F root x,rfl⟩

theorem auxiliaryCoverParent_surjective (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) :
    Function.Surjective (fun y => gadgetParent F root hk hcycle r i (C.parent y)) := by
  intro x
  refine ⟨C.free (auxiliaryOldFreeName F root x),?_⟩
  change gadgetParent F root hk hcycle r i (C.parent (C.free (auxiliaryOldFreeName F root x)))=x
  rw [C.parent_free]
  rfl

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

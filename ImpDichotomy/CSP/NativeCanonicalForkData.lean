import ImpDichotomy.CSP.NativePhysicalRectangles
import ImpDichotomy.CSP.NativeScopedCanonicalSystems
import ImpDichotomy.CSP.RenamedForkData
import ImpDichotomy.CSP.NativeScopedPaths
import ImpDichotomy.CSP.ScopedNativePaths

/-!
# Actual native fork certificates give canonical scoped fork certificates

Criticality follows from actual canonical cruciality and compatibility;
subdirectness follows from actual native cycle consistency. The coordinate
rectangle laws are transported through the literal physical coordinate
equivalence, variable equivalence and exact constraint numbering. No
identity between the native and canonical systems is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

theorem System.rectangular_of_system_eq
    {V : Type} {E : V → Type} {l : ℕ} {Q R : System V E l}
    [hQ : ∀ j,DecidableEq (Q.constraint j).Index] [hR : ∀ j,DecidableEq (R.constraint j).Index]
    (h : Q=R) (hrect : ∀ j,IsRectangular (R.constraint j).relation) :
    ∀ j,IsRectangular (Q.constraint j).relation := by
  cases h
  have hi : hQ=hR := Subsingleton.elim _ _
  cases hi
  exact hrect

variable {D : Type} [Fintype D] [DecidableEq D]
  {n m r : ℕ} {w : (Fin r → D) → D} {B T : ClosedDomains (X := Fin n) w}
  {P : System (Fin n) (fun x => (B.domains x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index]

theorem ForkData.toScoped_domainSystem
    (F : ForkData P (fun x => B.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    [∀ x,Nonempty (B.domains x : Set D)] (hcycle : P.IsPathCycleConsistent) :
    ForkData (P.toScoped.domainSystem B) (P.toScoped.domainOperations B) := by
  have hP : P.PreservedBy (fun x => B.operation x) := fun j => (F.critical j).meet_irreducible.closed
  have hclosed := P.toScoped_constraints_closed B.closed hP
  have hcompat := P.toScoped.domainSystem_compatible B hclosed
  have hcanoncr := hcr.toScoped_domainSystem T hinj
  have hrawcycle := P.toScoped_cycleConsistent hcycle
  have hcanoncycle := P.toScoped.domainSystem_pathCycle B hrawcycle
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (hcanoncr.constraint j).isCritical (P.toScoped.domainSystem_scope_injective B j) (hcompat j)
  · exact System.subdirect_of_pathCycle hcanoncycle
  · have hrenamed : ∀ j,IsRectangular
        ((P.physicalSystem.renameVariables P.scopedVariableEquiv.symm).constraint j).relation := by
      intro j
      exact (P.physicalSystem.constraint j).renamed_rectangular
        P.scopedVariableEquiv P.scopedVariableEquiv.symm P.scopedVariableEquiv.apply_symm_apply
        ((P.constraint j).rectangular_typedPhysicalRelation (hinj j) (F.rectangular j))
    have hreindexed : ∀ j,IsRectangular
        (((P.toScoped.domainSystem B).reindexConstraints P.scopedIndexEquiv).constraint j).relation := by
      exact System.rectangular_of_system_eq P.canonical_reindexed_eq_physical hrenamed
    intro j
    obtain ⟨i,rfl⟩ := P.scopedIndexEquiv.surjective j
    exact hreindexed i

end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.CSP.AuxiliaryGluedThreeCopies
import ImpDichotomy.CSP.AuxiliaryGluedBackgroundRows
import ImpDichotomy.CSP.CaseTwoFirstBridge

/-!
# Actual T3 key-family three-copy disjointness from smaller nonlinear induction

No parallelogram property, copied replacement UNSAT premise, or supplied
body-extension witness remains. The actual source strategy is copied into
the concrete family formula and the checked source-9.9 theorem is applied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance familyThreeCopyGadgetFintype (root : Fin m) :
    Fintype (GadgetVariable F root) := Fintype.ofFinite _

noncomputable local instance familyThreeCopyNameDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) :
    DecidableEq (Parented.Variables (auxiliaryGluedBodies F root hk hcycle r i K)) := Classical.decEq _

omit [DecidableEq D] in
private theorem auxiliaryBoundaryInclusion_splice (hBA : A.subset B)
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (S : Set (auxiliaryFreeNames F root)) [DecidablePred (fun z => z∈S)]
    (a b : BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)) :
    auxiliaryBoundaryInclusion F hBA root hk hcycle r i (splice S a b)=
      splice S (auxiliaryBoundaryInclusion F hBA root hk hcycle r i a)
        (auxiliaryBoundaryInclusion F hBA root hk hcycle r i b) := by
  funext z
  by_cases hz : z∈S <;> simp only [auxiliaryBoundaryInclusion,splice,hz,if_true,if_false]

set_option maxHeartbeats 2500000 in
theorem auxiliaryFamilyThreeCopyUnsat_of_earlier_nonlinear_source
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (source : ReductionStrategy P.toScoped v) (hsource : source.IsMinimal)
    (hfinal : source.stages (Fin.last source.length)=B)
    (h97 : SmallerNonlinearIH v (source.profileRank (Fin.last source.length)+1))
    (root : Fin m) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hne : ((F.componentSystem root).restrictedSolutions (A.relative B)).Nonempty) :
    AuxiliaryFamilyThreeCopyUnsat F (A := A) (B := B) root (by omega) hcycle r i := by
  classical
  intro K s S inst
  let C := auxiliaryGluedBodies F root (by omega) hcycle r i K
  let gp := gadgetParent F root (by omega) hcycle r i
  let Q := auxiliaryBackground F root (by omega) hcycle r i
  let boundary := fun z : auxiliaryFreeNames F root => z.val
  let current := fun z => A.relative B (gp (Parented.parent C z))
  have hcopy := auxiliaryGlued_threeCopyUnsat_of_earlier_nonlinear F hmin hw hk hinj hcycle hirr
    source hsource hfinal h97 root r i K hsub hne s
  have hdisj := Parented.selected_boundary_disjoint_of_threeCopy_unsat C Subtype.val_injective s Q current S
    (hcopy (sharedCorners (A := fun z => (A.domains (gp z) : Set D)) boundary (fun j => (C j).bundle) s S))
  apply Set.disjoint_left.mpr
  intro a haQ haR
  rw [K.threeCopyReplacement_relation Subtype.val_injective s S] at haR
  obtain ⟨⟨b,hab,hba,hb⟩,hother⟩ := haR
  have hrawQ := auxiliaryBackground_mem_backgroundRowRelation F hmin.1.1 root (by omega) hcycle r i K s haQ hother hb
  have hab' := auxiliaryCover_mem_bodyRowRelation F hmin.1.1 root (by omega) hcycle r i K s hab
  have hba' := auxiliaryCover_mem_bodyRowRelation F hmin.1.1 root (by omega) hcycle r i K s hba
  have hb' := auxiliaryCover_mem_bodyRowRelation F hmin.1.1 root (by omega) hcycle r i K s hb
  rw [auxiliaryBoundaryInclusion_splice] at hab' hba'
  exact Set.disjoint_left.mp hdisj hrawQ ⟨auxiliaryBoundaryInclusion F hmin.1.1 root (by omega) hcycle r i b,hab',hba',hb'⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

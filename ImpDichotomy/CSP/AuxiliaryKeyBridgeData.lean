import ImpDichotomy.CSP.AuxiliaryCoverCongruences
import ImpDichotomy.CSP.NativeCoverBoundaryPairs
import ImpDichotomy.CSP.AuxiliaryKeyCoverDomains
import ImpDichotomy.CSP.NonlinearKeyInstanceBridges
import ImpDichotomy.CSP.NativeScopedSystems

/-!
# The actual native source 8.23 data for an auxiliary copied cover

All ambient/reduced subdirectness, scope injectivity, table stability,
native coordinate updates, least-cover pairs and keyness are derived
from the literal cover and the original minimal reduction.  The actual
cover's parallelogram property is the remaining precise source 9.9 input.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance auxKeyCarrierDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) : DecidableEq C.carrier := Classical.decEq _

noncomputable local instance auxKeyIndexDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (t : Fin C.problem.constraints.length) :
    DecidableEq ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index :=
  inferInstanceAs (DecidableEq (Fin ((auxiliaryBody F root hk hcycle r i).namedLanguage.arity
    (C.problem.constraints.get t).symbol)))

noncomputable def auxiliaryCoverCoordinates (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) : Presentation.FreeCoordinates C :=
  C.freeCoordinates Subtype.val_injective

set_option maxHeartbeats 1000000 in
omit [DecidableEq D] in
theorem auxiliaryCover_ambient_subdirect (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions) :
    IsSubdirectRelation (C.domainSystem
      (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions := by
  apply C.domainSystem_subdirect (fun z => A.domains (gadgetParent F root hk hcycle r i z))
  intro z b
  obtain ⟨a,ha,haz⟩ := auxiliaryBody_subdirect F root hk hcycle r i hsub z b
  refine ⟨a,?_,haz⟩
  change (fun z => (a z).val) ∈ (auxiliaryBody F root hk hcycle r i).namedInstance.toHeterogeneous.Solutions
  rw [Instance.toHeterogeneous_solutions]
  exact ((auxiliaryBody F root hk hcycle r i).namedInstance_solution_iff a).mpr ha

abbrev AuxiliaryCoverKeyData (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (j : Fin (F.outsideRecords root).length) :=
  KeyBridgeData (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z)))
    (fun y => A.operation (gadgetParent F root hk hcycle r i (C.parent y)))
    (fun y => A.relative B (gadgetParent F root hk hcycle r i (C.parent y)))
    (auxiliaryCoverCoordinates F root hk hcycle r i C).image
    ((auxiliaryCoverCoordinates F root hk hcycle r i C).indices (auxiliaryU2 F root))
    ((auxiliaryCoverCoordinates F root hk hcycle r i C).indices (auxiliaryCoordinate F root j))

set_option maxHeartbeats 400000 in
noncomputable def auxiliaryCoverKeyData
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (harity : 2≤k)
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (j : Fin (F.outsideRecords root).length)
    (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hne : ((F.componentSystem root).restrictedSolutions (A.relative B)).Nonempty)
    (hkey : IsKey (C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z))))
    (hrect : HasParallelogramProperty (C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z))))
    (u a d : BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root))
    (hu : u ∈ C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z)))
    (ha : a ∈ C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z)))
    (hufail : Function.update u (auxiliaryU2 F root) (d (auxiliaryU2 F root)) ∉
      C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z)))
    (hafail : Function.update a (auxiliaryCoordinate F root j) (d (auxiliaryCoordinate F root j)) ∉
      C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z)))
    (hupair : ((u (auxiliaryU2 F root)).val,(d (auxiliaryU2 F root)).val) ∈
      subtypeValuePairs (chosenStableCover (selectedFork_irreducible F root hk hcycle r i)))
    (hapair : ((a (auxiliaryCoordinate F root j)).val,(d (auxiliaryCoordinate F root j)).val) ∈
      subtypeValuePairs (chosenStableCover (F.outsideRecords_irreducible root j))) :
    AuxiliaryCoverKeyData F (A := A) (B := B) root hk hcycle r i C j := by
  classical
  let E := auxiliaryCoverCoordinates F (A := A) root hk hcycle r i C
  let AD := fun z => A.domains (gadgetParent F root hk hcycle r i z)
  let BD := fun z => B.domains (gadgetParent F root hk hcycle r i z)
  have hBA : ∀ z,BD z ⊆ AD z := fun z => hmin.1.1 _
  let seed := Classical.choose hne
  have hseed := (Classical.choose_spec hne).1
  have hseedB := (Classical.choose_spec hne).2
  have hred := auxiliaryBody_cover_minimal_subdirect F hmin root harity hcycle r i
    (fun _ => Finset.mem_univ _) hw hsub ⟨seed,hseed,hseedB⟩ C
  refine {
    distinct := ?distinct
    ambient_subdirect := ?ambient_subdirect
    scope_injective := ?scope_injective
    reduced_rectangular := ?reduced_rectangular
    reduced_subdirect := ?reduced_subdirect
    reduced_key := ?reduced_key
    left := auxiliaryCoverCongruence F root hk hcycle r i C (auxiliaryU2 F root) (selectedFork F root hk hcycle r i)
    right := auxiliaryCoverCongruence F root hk hcycle r i C (auxiliaryCoordinate F root j) ((F.outsideRecords root).get j).2
    left_irreducible := ?left_irreducible
    right_irreducible := ?right_irreducible
    left_stable := ?left_stable
    right_stable := ?right_stable
    left_tuple := E.nestedValuesEquiv AD BD hBA u
    right_tuple := E.nestedValuesEquiv AD BD hBA a
    left_mem := ?left_mem
    right_mem := ?right_mem
    left_alternative := E.nestedValuesEquiv AD BD hBA d (E.indices (auxiliaryU2 F root))
    right_alternative := E.nestedValuesEquiv AD BD hBA d (E.indices (auxiliaryCoordinate F root j))
    left_failure := ?left_failure
    right_failure := ?right_failure
    left_cover_pair := ?left_cover_pair
    right_cover_pair := ?right_cover_pair
  }
  case distinct =>
    intro h
    have heq := E.indices.injective h
    exact Sum.noConfusion (congrArg Subtype.val heq)
  case ambient_subdirect =>
    exact auxiliaryCover_ambient_subdirect F root hk hcycle r i C hsub
  case scope_injective =>
    exact auxiliaryCover_scope_injective F root hk hcycle r i C hinj
  case reduced_rectangular =>
    exact (E.parallelogram_nativeBoundary AD BD hBA hrect).rectangular
  case reduced_subdirect =>
    exact E.nativeBoundary_subdirect AD BD hBA hred
  case reduced_key =>
    obtain ⟨key,hkey⟩ := hkey
    exact ⟨_,E.keyTuple_nativeBoundary AD BD hBA hkey⟩
  case left_irreducible =>
    exact auxiliaryCoverCongruence_irreducible F root hk hcycle r i C
      (auxiliaryU2 F root) (selectedFork F root hk hcycle r i)
      (selectedFork_irreducible F root hk hcycle r i)
  case right_irreducible =>
    exact auxiliaryCoverCongruence_irreducible F root hk hcycle r i C
      (auxiliaryCoordinate F root j) ((F.outsideRecords root).get j).2
      (F.outsideRecords_irreducible root j)
  case left_stable =>
    exact auxiliaryCoverCongruence_table_stable F root hk hcycle r i C
      (auxiliaryU2 F root) (selectedFork F root hk hcycle r i)
      (auxiliaryCover_table_stable_u2 F root hk hcycle r i C hinj
        (fun z => seed (gadgetParent F root hk hcycle r i z)))
  case right_stable =>
    exact auxiliaryCoverCongruence_table_stable F root hk hcycle r i C
      (auxiliaryCoordinate F root j) ((F.outsideRecords root).get j).2
      (auxiliaryCover_table_stable_auxiliary F root hk hcycle r i C j hinj
        (fun z => seed (gadgetParent F root hk hcycle r i z)))
  case left_mem =>
    rw [E.relation_eq_nativeBoundary AD BD hBA] at hu
    exact hu
  case right_mem =>
    rw [E.relation_eq_nativeBoundary AD BD hBA] at ha
    exact ha
  case left_failure =>
    exact E.nativeBoundary_update_failure AD BD hBA u d (auxiliaryU2 F root) hufail
  case right_failure =>
    exact E.nativeBoundary_update_failure AD BD hBA a d (auxiliaryCoordinate F root j) hafail
  case left_cover_pair =>
    exact E.nestedValuesEquiv_cover_pair AD BD hBA
      (w := fun z => A.operation (gadgetParent F root hk hcycle r i z)) (auxiliaryU2 F root)
      (selectedFork F root hk hcycle r i)
      (selectedFork_irreducible F root hk hcycle r i) u d hupair
  case right_cover_pair =>
    exact E.nestedValuesEquiv_cover_pair AD BD hBA
      (w := fun z => A.operation (gadgetParent F root hk hcycle r i z)) (auxiliaryCoordinate F root j)
      ((F.outsideRecords root).get j).2
      (F.outsideRecords_irreducible root j) a d hapair

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

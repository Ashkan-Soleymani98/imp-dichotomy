import ImpDichotomy.CSP.AuxiliaryMinimalKeyBridges
import ImpDichotomy.CSP.MinimalCase2CoverFailures
import ImpDichotomy.CSP.KeyCoverParallelogram
import ImpDichotomy.CSP.AuxiliaryCoverBridgeTransport
import ImpDichotomy.CSP.ComponentSelectionConsequences

/-!
# The first actual Case 2 bridge from concrete three-copy induction inputs

The outstanding induction input names the literal selected-cover
three-copy formulas and the actual unchanged background. It supplies
neither a bridge nor rectangularity. The proved maximal-key-cover
argument derives the parallelogram property, after which all native
source 8.23 data and the actual first bridge are constructed internally.
The all-arity certified open witness remains an explicit separate input.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

def AuxiliaryFamilyThreeCopyUnsat (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) : Prop :=
  ∀ K : AuxiliaryKeyFamily F root hk hcycle r i B, ∀ s : K.relations,
    ∀ (S : Set (auxiliaryFreeNames F root)) [DecidablePred (fun x => x ∈ S)],
      Disjoint (boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root))
        ((K.threeCopyReplacement s S).relation (fun z => B.domains (gadgetParent F root hk hcycle r i z)))

noncomputable local instance firstBridgeCarrierDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) : DecidableEq C.carrier := Classical.decEq _

set_option maxHeartbeats 2000000 in
theorem exists_native_case2_auxiliary_bridge
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (harity : 2≤k)
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (W : CertifiedOpenWitness F root hk hcycle r i (A.relative B))
    (hcopy : AuxiliaryFamilyThreeCopyUnsat F (A := A) (B := B) root hk hcycle r i) :
    ∃ C : AuxiliaryPresentation F root hk hcycle r i, ∃ j : Fin (F.outsideRecords root).length,
      ∃ Z, IsBridge
        (auxiliaryCoverCongruence F root hk hcycle r i C (auxiliaryU2 F root)
          (selectedFork F root hk hcycle r i))
        (auxiliaryCoverCongruence F root hk hcycle r i C (auxiliaryCoordinate F root j)
          ((F.outsideRecords root).get j).2) Z ∧
        bridgeDiagonal Z = binaryProjection
          (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions
          (C.free (auxiliaryU2 F root)) (C.free (auxiliaryCoordinate F root j)) := by
  classical
  obtain ⟨K,s,j,_,hu,hufail,hupair,a,ha,hafail,hapair⟩ :=
    minimal_case2_exists_actual_auxiliary_cover_failures F hmin hw harity root hk hcycle hinj
      hcr hnot hsub hcase r i hbefore W
  let C := K.cover s
  have hkey : IsKey (C.relation (fun z => B.domains (gadgetParent F root hk hcycle r i z))) :=
    ⟨K.keyTuple s,K.key s⟩
  have hrect := K.parallelogram_of_threeCopy_unsat Subtype.val_injective (hcopy K) s
  have hne := F.component_restrictedSolutions_nonempty_of_crucial_not_connected hcr hnot root
  let N := auxiliaryCoverKeyData F (A := A) (B := B) hmin hw harity root hk hcycle r i C j hinj hsub hne hkey hrect
    (auxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2) a
    (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2)
    hu ha hufail hafail hupair hapair
  obtain ⟨Z,hZ,hdiag⟩ := auxiliaryCoverKeyData_bridge F hmin hw harity root hk hcycle r i C j N
  exact ⟨C,j,Z,hZ,hdiag⟩

set_option maxHeartbeats 2000000 in
theorem false_of_case2_certified_open_of_threeCopyUnsat
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (harity : 2≤k)
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (W : CertifiedOpenWitness F root hk hcycle r i (A.relative B))
    (hcopy : AuxiliaryFamilyThreeCopyUnsat F (A := A) (B := B) root hk hcycle r i) : False := by
  obtain ⟨C,j,Z,hZ,hdiag⟩ := exists_native_case2_auxiliary_bridge F hmin hw harity root hk hcycle hinj
    hcr hnot hsub hcase r i hbefore W hcopy
  exact false_of_native_case2_auxiliary_bridge F root hk hcycle hinj hw.1 harity
    (fun x => W.assignment (.inl (.inl x))) hsub hcase r i C j hZ hdiag.symm.subset

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

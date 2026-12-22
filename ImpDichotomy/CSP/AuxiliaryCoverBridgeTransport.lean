import ImpDichotomy.CSP.AuxiliaryCoverCongruences
import ImpDichotomy.CSP.AuxiliaryOriginalProjections
import ImpDichotomy.CSP.CaseTwoBridgeContradiction

/-!
# The actual native-cover bridge implies the source Case 2 contradiction

Equalities of the actual copied parents transport the first bridge back
to δ and the indexed outside congruence. Concrete component pullbacks
supply its diagonal inclusion. The second bridge and the adjacency
contradiction are constructed by the proved final Case 2 theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D} {A : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable def auxiliaryCoverParentBridge (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x y : auxiliaryFreeNames F root)
    (B : Set ((↥(A.domains (gadgetParent F root hk hcycle r i (C.parent (C.free x))) : Set D) ×
      ↥(A.domains (gadgetParent F root hk hcycle r i (C.parent (C.free x))) : Set D)) ×
      (↥(A.domains (gadgetParent F root hk hcycle r i (C.parent (C.free y))) : Set D) ×
      ↥(A.domains (gadgetParent F root hk hcycle r i (C.parent (C.free y))) : Set D)))) :=
  transportBridge (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (C.parent_free x) (C.parent_free y) B

theorem auxiliaryCoverParentBridge_isBridge (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x y : auxiliaryFreeNames F root)
    (c : OperationCongruence (A.operation (gadgetParent F root hk hcycle r i x.val)))
    (d : OperationCongruence (A.operation (gadgetParent F root hk hcycle r i y.val)))
    {B} (hB : IsBridge (auxiliaryCoverCongruence F root hk hcycle r i C x c)
      (auxiliaryCoverCongruence F root hk hcycle r i C y d) B) :
    IsBridge c d (auxiliaryCoverParentBridge F root hk hcycle r i C x y B) := by
  have h := transportBridge_isBridge
    (w := fun z => A.operation (gadgetParent F root hk hcycle r i z))
    (C.parent_free x) (C.parent_free y) hB
  dsimp only [auxiliaryCoverCongruence] at h
  rw [transportCongruence_symm_left (w := fun z => A.operation (gadgetParent F root hk hcycle r i z))
      (C.parent_free x).symm c,
    transportCongruence_symm_left (w := fun z => A.operation (gadgetParent F root hk hcycle r i z))
      (C.parent_free y).symm d] at h
  exact h

theorem auxiliaryCoverParentBridge_contains_projection (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (x y : auxiliaryFreeNames F root)
    {B} (hdiag : binaryProjection
      (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions
      (C.free x) (C.free y) ⊆ bridgeDiagonal B) :
    auxiliaryCoverParentProjection F root hk hcycle r i C x y ⊆
      bridgeDiagonal (auxiliaryCoverParentBridge F root hk hcycle r i C x y B) := by
  rintro p ⟨a,ha,hx,hy⟩
  have hp : (a (C.free x),a (C.free y)) ∈ bridgeDiagonal B := hdiag ⟨a,ha,rfl,rfl⟩
  change ((castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      (C.parent_free x).symm p.1,
    castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      (C.parent_free x).symm p.1),
    (castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      (C.parent_free y).symm p.2,
    castValue (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      (C.parent_free y).symm p.2)) ∈ B
  rw [←hx,←hy]
  simpa only [castValue_symm_left] using hp

theorem auxiliaryCoverParentBridge_contains_component (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (j : Fin (F.outsideRecords root).length)
    {B} (hdiag : binaryProjection
      (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions
      (C.free (auxiliaryU2 F root)) (C.free (auxiliaryCoordinate F root j)) ⊆ bridgeDiagonal B) :
    binaryProjection (F.componentSystem root).Solutions
      (parent F root ((selectedConstraint F root hk hcycle r).scope i))
      ((F.outsideRecords root).get j).1.val ⊆
      bridgeDiagonal (auxiliaryCoverParentBridge F root hk hcycle r i C
        (auxiliaryU2 F root) (auxiliaryCoordinate F root j) B) :=
  (component_projection_subset_auxiliaryCover F root hk hcycle r i C j).trans
    (auxiliaryCoverParentBridge_contains_projection F root hk hcycle r i C _ _ hdiag)

set_option maxHeartbeats 1000000 in
theorem false_of_native_case2_auxiliary_bridge (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hw : IsWeakNearUnanimity v) (harity : 2≤k)
    (seed : ∀ x,(A.domains x : Set D))
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (j : Fin (F.outsideRecords root).length)
    {B} (hB : IsBridge
      (auxiliaryCoverCongruence F root hk hcycle r i C (auxiliaryU2 F root)
        (selectedFork F root hk hcycle r i))
      (auxiliaryCoverCongruence F root hk hcycle r i C (auxiliaryCoordinate F root j)
        ((F.outsideRecords root).get j).2) B)
    (hdiag : binaryProjection
      (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions
      (C.free (auxiliaryU2 F root)) (C.free (auxiliaryCoordinate F root j)) ⊆ bridgeDiagonal B) : False := by
  exact false_of_case2_auxiliary_bridge F root hk hcycle hinj
    (fun x => restrictedOperation_isWeakNearUnanimity (A.closed x) hw) harity seed hsub hcase r i j
    (auxiliaryCoverParentBridge F root hk hcycle r i C (auxiliaryU2 F root) (auxiliaryCoordinate F root j) B)
    (auxiliaryCoverParentBridge_isBridge F root hk hcycle r i C _ _ _ _ hB)
    (auxiliaryCoverParentBridge_contains_component F root hk hcycle r i C j hdiag)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

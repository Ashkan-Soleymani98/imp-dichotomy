import ImpDichotomy.CSP.DoubleCopyForkCertificates
import ImpDichotomy.CSP.DoubleCopyScopeInjectivity
import ImpDichotomy.CSP.OptimalCoverNormalization
import ImpDichotomy.CSP.BridgeInsertionRepair
import ImpDichotomy.CSP.BridgeInsertionCovering
import ImpDichotomy.CSP.ExpandedCoverComposition

/-!
# The actual normalized bridge gadget at a copied constraint

The congruence and optimal bridge are constructed from the selected
original critical table.  Formula 2311 normalizes the bridge, and the
literal three-name insertion gives the full unsatisfiable gadget in
source 2314.  No bridge, fork, or selected-table certificate is supplied.
The reduced satisfiability after deleting its diagonal constraint is a
separate remaining step.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

abbrev SelectedValue (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :=
  A (parent F root ((selectedConstraint F root hk hcycle r).scope i))

noncomputable def selectedOptimalBridge (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    Set ((SelectedValue F root hk hcycle r i × SelectedValue F root hk hcycle r i) ×
      (SelectedValue F root hk hcycle r i × SelectedValue F root hk hcycle r i)) :=
  Classical.choose (exists_optimal_bridge (selectedFork F root hk hcycle r i)
    (selectedFork_irreducible F root hk hcycle r i).proper)

theorem selectedOptimalBridge_optimal (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    IsOptimalBridge (selectedFork F root hk hcycle r i) (selectedOptimalBridge F root hk hcycle r i) :=
  Classical.choose_spec (exists_optimal_bridge (selectedFork F root hk hcycle r i)
    (selectedFork_irreducible F root hk hcycle r i).proper)

noncomputable def selectedAlignedBridge (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :=
  coverAlignedBridge (selectedOptimalBridge F root hk hcycle r i)
    (chosenStableCover (selectedFork_irreducible F root hk hcycle r i))

theorem selectedAlignedBridge_optimal (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    IsOptimalBridge (selectedFork F root hk hcycle r i) (selectedAlignedBridge F root hk hcycle r i) :=
  (selectedOptimalBridge_optimal F root hk hcycle r i).coverAligned_optimal
    (selectedFork_irreducible F root hk hcycle r i)

theorem selectedAlignedBridge_diagonal_pair (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    {a b u v : SelectedValue F root hk hcycle r i}
    (h : ((a, b), (u, v)) ∈ selectedAlignedBridge F root hk hcycle r i) :
    (a, u) ∈ bridgeDiagonal (selectedAlignedBridge F root hk hcycle r i) := by
  unfold selectedAlignedBridge
  rw [coverAlignedBridge_diagonal (selectedOptimalBridge_optimal F root hk hcycle r i).reflexive
    (chosenStableCover_reflexive (selectedFork_irreducible F root hk hcycle r i))]
  exact coverAlignedBridge_diagonal_pair h

theorem selectedAlignedBridge_second_pair (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    {a b u v : SelectedValue F root hk hcycle r i}
    (h : ((a, b), (u, v)) ∈ selectedAlignedBridge F root hk hcycle r i) :
    (u, v) ∈ chosenStableCover (selectedFork_irreducible F root hk hcycle r i) :=
  coverAlignedBridge_second_pair h

noncomputable def selectedBridgeGadget (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :=
  BridgeInsertion.fullSystem (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i))

set_option maxHeartbeats 800000 in
theorem selectedBridgeGadget_compatible (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    ∀ j, ((selectedBridgeGadget F root hk hcycle r i).constraint j).Compatible
      (fun z => w (parent F root (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
        (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z))) :=
  BridgeInsertion.full_compatible (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (prefixSystem_compatible F root hk hcycle r.val) (selectedAlignedBridge_optimal F root hk hcycle r i).bridge

set_option maxHeartbeats 800000 in
theorem selectedBridgeGadget_expanded (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering (prefixSystem F root hk hcycle r.val)
      (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
        (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i)
      (selectedBridgeGadget F root hk hcycle r i) :=
  BridgeInsertion.full_expanded (w := fun z => w (parent F root z))
    (c := selectedFork F root hk hcycle r i) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (system_scope_injective F root hk hcycle (prefixTables F root r.val) hinj)
    (selectedAlignedBridge_optimal F root hk hcycle r i).reflexive

set_option maxHeartbeats 800000 in
theorem selectedBridgeGadget_expanded_original (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P (fun z => parent F root
      (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
        (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z))
      (selectedBridgeGadget F root hk hcycle r i) :=
  (prefixSystem_expanded F root hk hcycle r.val hinj).trans
    (selectedBridgeGadget_expanded F root hk hcycle r i hinj)

theorem selectedBridgeGadget_unsatisfiable (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) (D : ∀ x, Set (A x))
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => D (parent F root z)) = ∅) :
    (selectedBridgeGadget F root hk hcycle r i).restrictedSolutions
      (fun z => D (parent F root
        (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
          (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z))) = ∅ := by
  exact BridgeInsertion.full_restricted_unsatisfiable_of_original
    (w := fun z => w (parent F root z)) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedConstraint_scope_injective F root hk hcycle r hinj)
    (selectedConstraint_rectangular F root hk hcycle r i) rfl
    (selectedAlignedBridge_optimal F root hk hcycle r i).bridge (fun z => D (parent F root z)) hbefore

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

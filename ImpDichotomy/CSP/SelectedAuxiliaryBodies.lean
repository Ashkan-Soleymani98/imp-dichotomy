import ImpDichotomy.CSP.DoubleCopyBridgeGadget
import ImpDichotomy.CSP.SystemConstraintSelections

/-!
# The literal auxiliary subsystem Υ in Zhuk 9.13

Filter the actual gadget's finite constraint indices by occurrence of a
prime component copy or the fresh replacement name.  The complementary
indices form its background.  Both systems retain the original physical
variables and constraint tables.  Their conjunction is exactly the full
gadget, including nullary and repeated-scope constraints.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

abbrev GadgetVariable (root : Fin m) := BridgeInsertion.Variable (Variable F root)

noncomputable def gadgetParent (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) (z : GadgetVariable F root) : X :=
  parent F root (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z)

def InternalName (root : Fin m) : GadgetVariable F root → Prop
  | .inl (.inr (.inl (side, _))) => side = 0
  | .inr fresh => fresh = 0
  | _ => False

abbrev GadgetIndex (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :=
  Fin (BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i))).length

def TouchesInternal (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (j : GadgetIndex F root hk hcycle r i) : Prop :=
  ∃ q : ((selectedBridgeGadget F root hk hcycle r i).constraint j).Index,
    InternalName F root (((selectedBridgeGadget F root hk hcycle r i).constraint j).scope q)

noncomputable def bodyIndices (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :
    List (GadgetIndex F root hk hcycle r i) := by
  classical
  exact (List.ofFn (fun j : GadgetIndex F root hk hcycle r i => j)).filter
    (fun j => decide (TouchesInternal F root hk hcycle r i j))

noncomputable def backgroundIndices (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :
    List (GadgetIndex F root hk hcycle r i) := by
  classical
  exact (List.ofFn (fun j : GadgetIndex F root hk hcycle r i => j)).filter
    (fun j => decide (¬TouchesInternal F root hk hcycle r i j))

noncomputable def auxiliaryBody (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :=
  (selectedBridgeGadget F root hk hcycle r i).selectConstraints (bodyIndices F root hk hcycle r i).get

noncomputable def auxiliaryBackground (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :=
  (selectedBridgeGadget F root hk hcycle r i).selectConstraints (backgroundIndices F root hk hcycle r i).get

theorem mem_bodyIndices_iff (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (j : GadgetIndex F root hk hcycle r i) :
    j ∈ bodyIndices F root hk hcycle r i ↔ TouchesInternal F root hk hcycle r i j := by
  classical
  simp [bodyIndices]

theorem mem_backgroundIndices_iff (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (j : GadgetIndex F root hk hcycle r i) :
    j ∈ backgroundIndices F root hk hcycle r i ↔ ¬TouchesInternal F root hk hcycle r i j := by
  classical
  simp [backgroundIndices]

theorem auxiliaryBody_solutions_iff (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z)) :
    a ∈ (auxiliaryBody F root hk hcycle r i).Solutions ↔
      ∀ j, TouchesInternal F root hk hcycle r i j →
        ((selectedBridgeGadget F root hk hcycle r i).constraint j).Satisfies a := by
  constructor
  · intro ha j hj
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp ((mem_bodyIndices_iff F root hk hcycle r i j).mpr hj)
    exact hs ▸ ha s
  · intro ha s
    exact ha _ ((mem_bodyIndices_iff F root hk hcycle r i _).mp (List.get_mem _ s))

theorem auxiliaryBackground_solutions_iff (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z)) :
    a ∈ (auxiliaryBackground F root hk hcycle r i).Solutions ↔
      ∀ j, ¬TouchesInternal F root hk hcycle r i j →
        ((selectedBridgeGadget F root hk hcycle r i).constraint j).Satisfies a := by
  constructor
  · intro ha j hj
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp ((mem_backgroundIndices_iff F root hk hcycle r i j).mpr hj)
    exact hs ▸ ha s
  · intro ha s
    exact ha _ ((mem_backgroundIndices_iff F root hk hcycle r i _).mp (List.get_mem _ s))

theorem gadget_solutions_iff_body_background (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z)) :
    a ∈ (selectedBridgeGadget F root hk hcycle r i).Solutions ↔
      a ∈ (auxiliaryBody F root hk hcycle r i).Solutions ∧
      a ∈ (auxiliaryBackground F root hk hcycle r i).Solutions := by
  classical
  rw [auxiliaryBody_solutions_iff, auxiliaryBackground_solutions_iff]
  constructor
  · exact fun ha => ⟨fun j _ => ha j, fun j _ => ha j⟩
  · rintro ⟨hbody, hbackground⟩ j
    by_cases hj : TouchesInternal F root hk hcycle r i j
    · exact hbody j hj
    · exact hbackground j hj

theorem auxiliaryBody_compatible (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index) :
    ∀ j, ((auxiliaryBody F root hk hcycle r i).constraint j).Compatible
      (fun z => w (gadgetParent F root hk hcycle r i z)) :=
  fun j => selectedBridgeGadget_compatible F root hk hcycle r i ((bodyIndices F root hk hcycle r i).get j)

theorem auxiliaryBody_expanded_original (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) :
    ExpandedCovering P (gadgetParent F root hk hcycle r i) (auxiliaryBody F root hk hcycle r i) := by
  constructor
  intro j
  exact (selectedBridgeGadget_expanded_original F root hk hcycle r i hinj).constraint
    ((bodyIndices F root hk hcycle r i).get j)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

import ImpDichotomy.CSP.CollapsedAuxiliaryCorners
import ImpDichotomy.CSP.DoubleCopySolutions

/-!
# Original component rows survive the actual open gadget

The selected replacement is at the literal copied-component position
m+r. Each original clause retains its distinct original position below
m. Thus an actual open-gadget solution satisfies every original clause
on its specified old/double-prime names. In particular its old names give
an actual solution of Ω. No component-solution premise is needed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def originalPosition (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root) (j : Fin m) :
    Fin (constraints F root hk hcycle tables).length :=
  ⟨j.val, by rw [constraints_length]; omega⟩

theorem constraint_originalPosition (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root) (j : Fin m) :
    (system F root hk hcycle tables).constraint (originalPosition F root hk hcycle tables j) =
      originalConstraint F root j := by
  change (constraints F root hk hcycle tables)[j.val]'(by rw [constraints_length]; omega) = _
  simp only [constraints, List.append_assoc]
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem_ofFn, Fin.eta]

theorem originalPosition_ne_copied (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (j : Fin m) (r : Fin (F.componentList root).length) :
    originalPosition F root hk hcycle tables j ≠ copiedPosition F root hk hcycle tables r := by
  intro h
  have heq := congrArg Fin.val h
  change j.val = m+r.val at heq
  omega

theorem open_original_clause (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) (j : Fin m) :
    (originalConstraint F root j).Satisfies (BridgeInsertion.oldRead _ _ _ a) := by
  have hopen : ∀ c ∈ BridgeInsertion.openConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i), c.Satisfies a :=
    (ConstraintList.solutions_iff _ a).mp ha
  have horig := hopen (BridgeInsertion.originalConstraint (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (originalPosition F root hk hcycle (prefixTables F root r.val) j))
    (List.mem_append_left _ (List.mem_ofFn.mpr ⟨_,rfl⟩))
  rw [BridgeInsertion.originalConstraint,
    if_neg (originalPosition_ne_copied F root hk hcycle (prefixTables F root r.val) j r)] at horig
  change ((system F root hk hcycle (prefixTables F root r.val)).constraint
    (originalPosition F root hk hcycle (prefixTables F root r.val) j)).Satisfies
      (BridgeInsertion.oldRead _ _ _ a) at horig
  rwa [constraint_originalPosition] at horig

theorem open_old_component_solution (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) :
    oldRead F root (BridgeInsertion.oldRead _ _ _ a) ∈ (F.componentSystem root).Solutions := by
  intro j
  have h := (original_satisfies_iff F root ((F.componentList root).get j)
    (BridgeInsertion.oldRead _ _ _ a)).mp (open_original_clause F root hk hcycle r i a ha _)
  rw [if_pos (List.get_mem _ j)] at h
  exact h

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

import ImpDichotomy.CSP.OpenGadgetOriginalRows
import ImpDichotomy.CSP.StableCoverSymmetry

/-!
# Actual link rows and auxiliary σ* pairs of the open gadget

All link clauses are after the complete copied-component block, so none
is the selected copied clause. The actual finite list indices prove that
the open solution retains every coupling, stable cover and optimal link.
The old-to-double-prime cover and double-prime-to-y congruence then give
the actual old-to-y cover pair, with the orientation used in source 2332.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def linkConstraints (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) :=
  List.ofFn (couplingConstraint F root 0) ++ List.ofFn (couplingConstraint F root 1) ++
    List.ofFn (coverConstraint F root) ++
    (F.componentOptimalLinks root hk hcycle).map (optimalConstraint F root)

theorem constraints_eq_prefix_links (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root) :
    constraints F root hk hcycle tables =
      (List.ofFn (originalConstraint F root) ++ List.ofFn (copiedConstraint F root tables)) ++
        linkConstraints F root hk hcycle := by
  simp only [constraints, linkConstraints, List.append_assoc]

noncomputable def linkPosition (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (j : Fin (linkConstraints F root hk hcycle).length) : Fin (constraints F root hk hcycle tables).length :=
  ⟨m+(F.componentList root).length+j.val, by
    rw [constraints_eq_prefix_links]
    simp only [List.length_append,List.length_ofFn]
    omega⟩

theorem constraint_linkPosition (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (j : Fin (linkConstraints F root hk hcycle).length) :
    (system F root hk hcycle tables).constraint (linkPosition F root hk hcycle tables j) =
      (linkConstraints F root hk hcycle).get j := by
  change (constraints F root hk hcycle tables)[m+(F.componentList root).length+j.val]'(by
    rw [constraints_eq_prefix_links]
    simp only [List.length_append,List.length_ofFn]
    omega) = _
  simp only [constraints_eq_prefix_links]
  rw [List.getElem_append_right (by simp only [List.length_append,List.length_ofFn]; omega)]
  simp only [List.length_append,List.length_ofFn,Nat.add_sub_cancel_left]
  rfl

theorem linkPosition_ne_copied (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (j : Fin (linkConstraints F root hk hcycle).length) (r : Fin (F.componentList root).length) :
    linkPosition F root hk hcycle tables j ≠ copiedPosition F root hk hcycle tables r := by
  intro h
  have heq := congrArg Fin.val h
  change m+(F.componentList root).length+j.val=m+r.val at heq
  omega

theorem open_link_clause (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions)
    (c : Constraint (Variable F root) (fun y => A (parent F root y)))
    (hc : c ∈ linkConstraints F root hk hcycle) :
    c.Satisfies (BridgeInsertion.oldRead _ _ _ a) := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hopen : ∀ c ∈ BridgeInsertion.openConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i), c.Satisfies a :=
    (ConstraintList.solutions_iff _ a).mp ha
  have hlink := hopen (BridgeInsertion.originalConstraint (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (linkPosition F root hk hcycle (prefixTables F root r.val) j))
    (List.mem_append_left _ (List.mem_ofFn.mpr ⟨_,rfl⟩))
  rw [BridgeInsertion.originalConstraint,
    if_neg (linkPosition_ne_copied F root hk hcycle (prefixTables F root r.val) j r)] at hlink
  change ((system F root hk hcycle (prefixTables F root r.val)).constraint
    (linkPosition F root hk hcycle (prefixTables F root r.val) j)).Satisfies
      (BridgeInsertion.oldRead _ _ _ a) at hlink
  rw [constraint_linkPosition,hj] at hlink
  exact hlink

theorem open_auxiliary_cover_pair (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions)
    (j : Fin (F.outsideRecords root).length) :
    (a (.inl (.inr (.inr j))),
      a (.inl (.inl ((F.outsideRecords root).get j).1.val))) ∈
        chosenStableCover (F.outsideRecords_irreducible root j) := by
  have hcover := (cover_satisfies_iff F root j (BridgeInsertion.oldRead _ _ _ a)).mp
    (open_link_clause F root hk hcycle r i a ha _ (by
      simp only [linkConstraints,List.mem_append,List.mem_ofFn,or_assoc]
      exact Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))))
  have hcouple := (coupling_satisfies_iff F root 1 j (BridgeInsertion.oldRead _ _ _ a)).mp
    (open_link_clause F root hk hcycle r i a ha _ (by
      simp only [linkConstraints,List.mem_append,List.mem_ofFn,or_assoc]
      exact Or.inr (Or.inl ⟨j,rfl⟩)))
  apply chosenStableCover_symm (F.outsideRecords_irreducible root j)
  exact (chosenStableCover_stable (F.outsideRecords_irreducible root j)).2 _ _ _ hcouple hcover

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

import ImpDichotomy.CSP.PartiallyCollapsedAssignments

/-!
# The actual collapsed Υ row with a prescribed bridge-diagonal value

Prime and auxiliary names are collapsed to their old parent values;
double-prime names are retained. Both displayed fresh names take the
specified value u. All auxiliary constraints follow from the actual
component solution. The one remaining local hypothesis is the actual
optimal-bridge diagonal pair at u; its derivation from the component
paths is a separate source 2322--25 step.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

variable {X : Type} {A : X → Type} {m : ℕ} [DecidableEq X]

theorem renameAssignment_self_extension (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index) (a : ∀ x, A x)
    (u v : A ((P.constraint selected).scope i)) :
    Constraint.renameAssignment (parent P selected i) (rename P selected i) (parent_rename P selected i)
      (extend P selected i a (a ((P.constraint selected).scope i)) u v) = a := by
  rw [renamedAssignment_eq_update]
  change Function.update a ((P.constraint selected).scope i) (a ((P.constraint selected).scope i)) = a
  exact Function.update_eq_self _ _

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem partiallyCollapsed_selected_value (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) (a : ∀ y, A (parent F root y)) :
    partiallyCollapsedAssignment F root a ((selectedConstraint F root hk hcycle r).scope i) =
      oldRead F root a (parent F root ((selectedConstraint F root hk hcycle r).scope i)) := by
  apply partiallyCollapsed_eq_parent F root a
  have hnone : ∀ q : (selectedConstraint F root hk hcycle r).Index,
      ¬DoublePrimeName F root ((selectedConstraint F root hk hcycle r).scope q) := by
    rw [selectedConstraint_eq]
    intro q
    exact rename_zero_not_doublePrime F root _
  exact hnone i

noncomputable def collapsedGadgetAssignment (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ y, A (parent F root y)) (u : SelectedValue F root hk hcycle r i) :
    ∀ z, A (gadgetParent F root hk hcycle r i z) :=
  BridgeInsertion.extend (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (partiallyCollapsedAssignment F root a)
    (partiallyCollapsedAssignment F root a ((selectedConstraint F root hk hcycle r).scope i)) u u

set_option maxHeartbeats 800000 in
theorem collapsedGadgetAssignment_body_solution (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ y, A (parent F root y)) (u : SelectedValue F root hk hcycle r i)
    (ha : oldRead F root a ∈ (F.componentSystem root).Solutions)
    (hdiag : ((partiallyCollapsedAssignment F root a ((selectedConstraint F root hk hcycle r).scope i),
      partiallyCollapsedAssignment F root a ((selectedConstraint F root hk hcycle r).scope i)), (u,u)) ∈
        selectedAlignedBridge F root hk hcycle r i) :
    collapsedGadgetAssignment F root hk hcycle r i a u ∈ (auxiliaryBody F root hk hcycle r i).Solutions := by
  apply (auxiliaryBody_solutions_iff F root hk hcycle r i _).mpr
  intro j hj
  have hclause : ∀ c ∈ BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i)),
      (∃ q : c.Index, InternalName F root (c.scope q)) →
        c.Satisfies (collapsedGadgetAssignment F root hk hcycle r i a u) := by
    intro c hc htouch
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
        by_cases hs : s = copiedPosition F root hk hcycle (prefixTables F root r.val) r
        · subst s
          rw [BridgeInsertion.originalConstraint, if_pos rfl, Constraint.renamed_satisfies_iff]
          change ((prefixSystem F root hk hcycle r.val).constraint
            (copiedPosition F root hk hcycle (prefixTables F root r.val) r)).Satisfies
              (Constraint.renameAssignment _ _ _ (BridgeInsertion.extend _ _ _
                (partiallyCollapsedAssignment F root a)
                (partiallyCollapsedAssignment F root a ((selectedConstraint F root hk hcycle r).scope i)) u u))
          dsimp only [selectedConstraint]
          rw [BridgeInsertion.renameAssignment_self_extension (prefixSystem F root hk hcycle r.val)
            (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
            (partiallyCollapsedAssignment F root a) u u]
          change ((system F root hk hcycle (prefixTables F root r.val)).constraint
            (copiedPosition F root hk hcycle (prefixTables F root r.val) r)).Satisfies _
          rw [constraint_copiedPosition]
          exact partiallyCollapsed_copied_clause F root _ (coveredTables_include F root _) a ha r
        · have htouch' : ∃ q : ((prefixSystem F root hk hcycle r.val).constraint s).Index,
              InternalName F root (.inl (((prefixSystem F root hk hcycle r.val).constraint s).scope q)) := by
            rw [BridgeInsertion.originalConstraint, if_neg hs] at htouch
            exact htouch
          rw [BridgeInsertion.originalConstraint, if_neg hs]
          change ((prefixSystem F root hk hcycle r.val).constraint s).Satisfies
            (partiallyCollapsedAssignment F root a)
          exact partiallyCollapsed_internal_clause F root hk hcycle _ (coveredTables_include F root _)
            a ha _ (List.get_mem _ s) htouch'
      · rw [List.mem_singleton] at hc
        subst c
        exact hdiag
    · rw [List.mem_singleton] at hc
      subst c
      change (selectedFork F root hk hcycle r i).setoid.r u u
      exact (selectedFork F root hk hcycle r i).setoid.refl _
  exact hclause _ (List.get_mem _ j) hj

theorem collapsedGadgetAssignment_body_solution_of_parent_diagonal (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ y, A (parent F root y)) (u : SelectedValue F root hk hcycle r i)
    (ha : oldRead F root a ∈ (F.componentSystem root).Solutions)
    (hdiag : ((oldRead F root a (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      oldRead F root a (parent F root ((selectedConstraint F root hk hcycle r).scope i))), (u,u)) ∈
        selectedAlignedBridge F root hk hcycle r i) :
    collapsedGadgetAssignment F root hk hcycle r i a u ∈ (auxiliaryBody F root hk hcycle r i).Solutions := by
  apply collapsedGadgetAssignment_body_solution F root hk hcycle r i a u ha
  rw [partiallyCollapsed_selected_value]
  exact hdiag

theorem collapsedGadgetAssignment_domains (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ y, A (parent F root y)) (u : SelectedValue F root hk hcycle r i)
    (D : ∀ x, Set (A x)) (ha : ∀ y, a y ∈ D (parent F root y))
    (hu : u ∈ D (parent F root ((selectedConstraint F root hk hcycle r).scope i))) :
    ∀ z, collapsedGadgetAssignment F root hk hcycle r i a u z ∈
      D (gadgetParent F root hk hcycle r i z) := by
  intro z
  cases z with
  | inl y => exact partiallyCollapsed_domains F root a D ha y
  | inr q =>
      fin_cases q
      · exact partiallyCollapsed_domains F root a D ha _
      · exact hu
      · exact hu

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

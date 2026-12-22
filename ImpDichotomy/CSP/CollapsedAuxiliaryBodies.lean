import ImpDichotomy.CSP.SelectedAuxiliaryBodies

/-!
# Actual collapsed solutions of the auxiliary subsystem

Assign every physical name its original parent's component value.  Every
selected copied component table, congruence link, cover link, and bridge
is then satisfied by an actual solution of Ω.  Original constraints from
outside Ω cannot enter the scope-selected body.  This proves ambient
subdirectness and reduced nonemptiness of the literal body without a
fixed-tuple fresh-variable extension assumption.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem original_name_not_internal (root : Fin m) (j : Fin m) (x : X) :
    ¬InternalName F root (.inl (renameFor F root j x)) := by
  classical
  by_cases hj : j ∈ F.componentList root <;>
    by_cases hx : x ∈ F.componentMinVariables root <;>
    simp [renameFor, rename, InternalName, hj, hx]

theorem copied_pullback_component_solution (root : Fin m) (tables : Tables F root)
    (htables : ∀ s, (P.constraint ((F.componentList root).get s)).relation ⊆ tables s)
    (a : ∀ x, A x) (ha : a ∈ (F.componentSystem root).Solutions)
    (s : Fin (F.componentList root).length) :
    (copiedConstraint F root tables s).Satisfies (fun y => a (parent F root y)) := by
  apply (((P.constraint ((F.componentList root).get s)).withRelation (tables s)).renamed_pullback_satisfies_iff
    (parent F root) (rename F root 0) (parent_rename F root 0) a).mpr
  exact htables s (ha s)

theorem internal_prefix_clause_pullback (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (htables : ∀ s, (P.constraint ((F.componentList root).get s)).relation ⊆ tables s)
    (a : ∀ x, A x) (ha : a ∈ (F.componentSystem root).Solutions)
    (c : Constraint (Variable F root) (fun z => A (parent F root z)))
    (hc : c ∈ constraints F root hk hcycle tables)
    (htouch : ∃ q : c.Index, InternalName F root (.inl (c.scope q))) :
    c.Satisfies (fun y => a (parent F root y)) := by
  simp only [constraints, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨q, hq⟩ := htouch
    exact (original_name_not_internal F root s ((P.constraint s).scope q) hq).elim
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    exact copied_pullback_component_solution F root tables htables a ha s
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    exact (parentPairConstraint_reflexive_branch _ _ _ _ _ _
      (fun b => ((F.outsideRecords root).get s).2.setoid.refl b)).2 a
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    exact (parentPairConstraint_reflexive_branch _ _ _ _ _ _
      (fun b => ((F.outsideRecords root).get s).2.setoid.refl b)).2 a
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    exact (parentPairConstraint_reflexive_branch _ _ _ _ _ _
      (chosenStableCover_reflexive (F.outsideRecords_irreducible root s))).2 a
  · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hc
    have href := (F.componentLinks_valid root hk hcycle entry (List.mem_append.mpr (Or.inr he))).1
    exact (parentPairConstraint_reflexive_branch _ _ _ _ _ _ href).2 a

set_option maxHeartbeats 800000 in
theorem auxiliaryBody_pullback_component_solution (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ x, A x) (ha : a ∈ (F.componentSystem root).Solutions) :
    (fun z => a (gadgetParent F root hk hcycle r i z)) ∈
      (auxiliaryBody F root hk hcycle r i).Solutions := by
  apply (auxiliaryBody_solutions_iff F root hk hcycle r i _).mpr
  intro j hj
  have hclause : ∀ c ∈ BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i)),
      (∃ q : c.Index, InternalName F root (c.scope q)) →
        c.Satisfies (fun z => a (gadgetParent F root hk hcycle r i z)) := by
    intro c hc htouch
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
        by_cases hs : s = copiedPosition F root hk hcycle (prefixTables F root r.val) r
        · subst s
          rw [BridgeInsertion.originalConstraint, if_pos rfl]
          apply (Constraint.renamed_pullback_satisfies_iff (A := fun y : Variable F root => A (parent F root y))
            ((prefixSystem F root hk hcycle r.val).constraint
              (copiedPosition F root hk hcycle (prefixTables F root r.val) r))
            (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
              (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i)
            (BridgeInsertion.rename (prefixSystem F root hk hcycle r.val)
              (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i)
            (BridgeInsertion.parent_rename _ _ _) (fun y => a (parent F root y))).mpr
          change ((system F root hk hcycle (prefixTables F root r.val)).constraint
            (copiedPosition F root hk hcycle (prefixTables F root r.val) r)).Satisfies _
          rw [constraint_copiedPosition]
          exact copied_pullback_component_solution F root _ (coveredTables_include F root _) a ha r
        · have htouch' : ∃ q : ((prefixSystem F root hk hcycle r.val).constraint s).Index,
              InternalName F root (.inl (((prefixSystem F root hk hcycle r.val).constraint s).scope q)) := by
            rw [BridgeInsertion.originalConstraint, if_neg hs] at htouch
            exact htouch
          rw [BridgeInsertion.originalConstraint, if_neg hs]
          apply (Constraint.renamed_pullback_satisfies_iff (A := fun y : Variable F root => A (parent F root y))
            ((prefixSystem F root hk hcycle r.val).constraint s)
            (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
              (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i)
            Sum.inl (fun _ => rfl) (fun y => a (parent F root y))).mpr
          exact internal_prefix_clause_pullback F root hk hcycle _ (coveredTables_include F root _)
            a ha _ (List.get_mem _ s) htouch'
      · rw [List.mem_singleton] at hc
        subst c
        exact (parentQuadConstraint_reflexive_branch (X := Variable F root)
          (A := fun y => A (parent F root y)) _ _ _ _ _ _ _ _ _ _
          (selectedAlignedBridge_optimal F root hk hcycle r i).reflexive).2 (fun y => a (parent F root y))
    · rw [List.mem_singleton] at hc
      subst c
      exact (parentPairConstraint_reflexive_branch (X := Variable F root)
        (A := fun y => A (parent F root y)) _ _ _ _ _ _
        (R := congruencePairs (selectedFork F root hk hcycle r i))
        (fun b => (selectedFork F root hk hcycle r i).setoid.refl b)).2 (fun y => a (parent F root y))
  exact hclause _ (List.get_mem _ j) hj

theorem auxiliaryBody_subdirect (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions) :
    IsSubdirectRelation (auxiliaryBody F root hk hcycle r i).Solutions := by
  intro z b
  obtain ⟨a, ha, haz⟩ := hsub (gadgetParent F root hk hcycle r i z) b
  exact ⟨(fun z => a (gadgetParent F root hk hcycle r i z)),
    auxiliaryBody_pullback_component_solution F root hk hcycle r i a ha, haz⟩

theorem auxiliaryBody_restricted_nonempty (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) (D : ∀ x, Set (A x))
    (hne : ((F.componentSystem root).restrictedSolutions D).Nonempty) :
    ((auxiliaryBody F root hk hcycle r i).restrictedSolutions
      (fun z => D (gadgetParent F root hk hcycle r i z))).Nonempty := by
  obtain ⟨a, ha, haD⟩ := hne
  exact ⟨(fun z => a (gadgetParent F root hk hcycle r i z)),
    auxiliaryBody_pullback_component_solution F root hk hcycle r i a ha,
    fun z => haD (gadgetParent F root hk hcycle r i z)⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

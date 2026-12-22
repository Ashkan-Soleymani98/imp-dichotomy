import ImpDichotomy.CSP.DoubleCopySolutions

/-!
# Preservation and expanded covering at each actual double-copy stage

The current copied table is selected between the actual original table
and its actual least compatible cover by a finite Boolean flag.  Every
stage is an expanded covering preserved by the inherited operation; no
preservation or covering certificate for an assembled stage is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def coveredTables (root : Fin m) (covered : Fin (F.componentList root).length → Bool) :
    Tables F root := fun j => if covered j then F.constraintCover ((F.componentList root).get j)
      else (P.constraint ((F.componentList root).get j)).relation

omit [Fintype X] [DecidableEq X] in
theorem coveredTables_include (root : Fin m) (covered : Fin (F.componentList root).length → Bool)
    (j : Fin (F.componentList root).length) :
    (P.constraint ((F.componentList root).get j)).relation ⊆ coveredTables F root covered j := by
  unfold coveredTables
  split_ifs
  · exact (F.constraintCover_strict _).le
  · exact Set.Subset.refl _

omit [Fintype X] [DecidableEq X] in
theorem coveredTables_closed (root : Fin m) (covered : Fin (F.componentList root).length → Bool)
    (j : Fin (F.componentList root).length) :
    IsSubuniverse (Relations.productOperation (fun i => w ((P.constraint ((F.componentList root).get j)).scope i)))
      (coveredTables F root covered j) := by
  unfold coveredTables
  split_ifs
  · exact F.constraintCover_closed _
  · exact (F.critical _).meet_irreducible.closed

theorem system_compatible_of_tables (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root)
    (htables : ∀ j, IsSubuniverse (Relations.productOperation
      (fun i => w ((P.constraint ((F.componentList root).get j)).scope i))) (tables j)) :
    ∀ j, ((system F root hk hcycle tables).constraint j).Compatible (fun z => w (parent F root z)) := by
  apply ConstraintList.compatible
  intro c hc
  simp only [constraints, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact (P.constraint j).renamed_compatible _ _ _ w (F.critical j).meet_irreducible.closed
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact ((P.constraint ((F.componentList root).get j)).withRelation (tables j)).renamed_compatible
      _ _ _ w (htables j)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact parentPairConstraint_compatible _ _ _ _ _ _ w (congruencePairs_compatible _)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact parentPairConstraint_compatible _ _ _ _ _ _ w (congruencePairs_compatible _)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact parentPairConstraint_compatible _ _ _ _ _ _ w
      (chosenStableCover_compatible (F.outsideRecords_irreducible root j))
  · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hc
    have hvalid := F.componentLinks_valid root hk hcycle entry (List.mem_append.mpr (Or.inr he))
    exact parentPairConstraint_compatible _ _ _ _ _ _ w hvalid.2

theorem system_expanded_of_tables (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (htables : ∀ j, (P.constraint ((F.componentList root).get j)).relation ⊆ tables j) :
    ExpandedCovering P (parent F root) (system F root hk hcycle tables) := by
  constructor
  intro j
  have hc := List.get_mem (constraints F root hk hcycle tables) j
  change _ ∨ _
  change ((system F root hk hcycle tables).constraint j) ∈ constraints F root hk hcycle tables at hc
  generalize heq : (system F root hk hcycle tables).constraint j = c at hc ⊢
  simp only [constraints, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    refine Or.inl ⟨?_, r, ?_⟩
    · rw [originalConstraint, Constraint.renamed_parent_scope_eq]
      exact hinj r
    · exact (P.constraint r).renamed_parent_weakerEquivalent _ _ _
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    refine Or.inl ⟨?_, (F.componentList root).get r, ?_⟩
    · rw [copiedConstraint, Constraint.renamed_parent_scope_eq]
      exact hinj _
    · apply Constraint.WeakerOrEquivalent.trans
        (((P.constraint ((F.componentList root).get r)).withRelation (tables r)).renamed_parent_weakerEquivalent
          (parent F root) (rename F root 0) (parent_rename F root 0))
      exact ⟨Set.Subset.refl _, fun _ h => htables r h⟩
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    exact Or.inr (parentPairConstraint_reflexive_branch _ _ _ _ _ _ (fun a =>
      ((F.outsideRecords root).get r).2.setoid.refl a))
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    exact Or.inr (parentPairConstraint_reflexive_branch _ _ _ _ _ _ (fun a =>
      ((F.outsideRecords root).get r).2.setoid.refl a))
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    exact Or.inr (parentPairConstraint_reflexive_branch _ _ _ _ _ _
      (chosenStableCover_reflexive (F.outsideRecords_irreducible root r)))
  · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hc
    have hvalid := F.componentLinks_valid root hk hcycle entry (List.mem_append.mpr (Or.inr he))
    exact Or.inr (parentPairConstraint_reflexive_branch _ _ _ _ _ _ hvalid.1)

theorem coveredSystem_compatible (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (covered : Fin (F.componentList root).length → Bool) :
    ∀ j, ((system F root hk hcycle (coveredTables F root covered)).constraint j).Compatible
      (fun z => w (parent F root z)) :=
  system_compatible_of_tables F root hk hcycle _ (coveredTables_closed F root covered)

theorem coveredSystem_expanded (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (covered : Fin (F.componentList root).length → Bool)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P (parent F root) (system F root hk hcycle (coveredTables F root covered)) :=
  system_expanded_of_tables F root hk hcycle _ hinj (coveredTables_include F root covered)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

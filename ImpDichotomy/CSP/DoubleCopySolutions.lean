import ImpDichotomy.CSP.ComponentDoubleCopies
import ImpDichotomy.CSP.RectangularRowReplacement
import ImpDichotomy.CSP.NativeDomainExtensions

/-!
# Actual solution readbacks for the Case 2 double-copy system

Two congruence links through the actual auxiliary value relate the
primed and double-primed values for every outside occurrence.  With the
initial literal tables, rectangular row replacement therefore recovers
an actual original solution and preserves all reduced domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem original_satisfies_iff (root : Fin m) (j : Fin m) (a : ∀ z, A (parent F root z)) :
    (originalConstraint F root j).Satisfies a ↔
      if j ∈ F.componentList root then (P.constraint j).Satisfies (oldRead F root a)
      else (P.constraint j).Satisfies (read F root 1 a) := by
  rw [originalConstraint, Constraint.renamed_satisfies_iff]
  by_cases hj : j ∈ F.componentList root
  · rw [if_pos hj]
    have heq : Constraint.renameAssignment (parent F root) (renameFor F root j)
        (parent_renameFor F root j) a = oldRead F root a := by
      funext x
      have hx : renameFor F root j x = Sum.inl x := if_pos hj
      change castValue (A := A) (congrArg (parent F root) hx)
        (a (renameFor F root j x)) = a (.inl x)
      rw [castValue_comp (parent F root) hx (a (renameFor F root j x))]
      exact castValue_assignment hx a
    rw [heq]
  · rw [if_neg hj]
    have heq : Constraint.renameAssignment (parent F root) (renameFor F root j)
        (parent_renameFor F root j) a = read F root 1 a := by
      funext x
      have hx : renameFor F root j x = rename F root 1 x := if_neg hj
      change castValue (A := A) ((congrArg (parent F root) hx).trans (parent_rename F root 1 x))
        (a (renameFor F root j x)) = castValue (parent_rename F root 1 x) (a (rename F root 1 x))
      rw [castValue_trans (congrArg (parent F root) hx) (parent_rename F root 1 x)
        (a (renameFor F root j x)), castValue_comp (parent F root) hx (a (renameFor F root j x))]
      exact congrArg (castValue (A := A) (parent_rename F root 1 x)) (castValue_assignment hx a)
    rw [heq]

theorem copied_satisfies_iff (root : Fin m) (tables : Tables F root)
    (j : Fin (F.componentList root).length) (a : ∀ z, A (parent F root z)) :
    (copiedConstraint F root tables j).Satisfies a ↔
      (fun i => read F root 0 a ((P.constraint ((F.componentList root).get j)).scope i)) ∈ tables j := Iff.rfl

theorem coupling_satisfies_iff (root : Fin m) (side : Fin 2)
    (j : Fin (F.outsideRecords root).length) (a : ∀ z, A (parent F root z)) :
    (couplingConstraint F root side j).Satisfies a ↔
      ((F.outsideRecords root).get j).2.setoid.r
        (read F root side a ((F.outsideRecords root).get j).1.val) (a (.inr (.inr j))) := Iff.rfl

theorem cover_satisfies_iff (root : Fin m) (j : Fin (F.outsideRecords root).length)
    (a : ∀ z, A (parent F root z)) :
    (coverConstraint F root j).Satisfies a ↔
      (oldRead F root a ((F.outsideRecords root).get j).1.val,
        read F root 1 a ((F.outsideRecords root).get j).1.val) ∈
          chosenStableCover (F.outsideRecords_irreducible root j) := Iff.rfl

theorem optimal_satisfies_iff (root : Fin m)
    (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root))
    (a : ∀ z, A (parent F root z)) :
    (optimalConstraint F root entry).Satisfies a ↔
      (oldRead F root a entry.1.val, read F root 0 a entry.1.val) ∈ entry.2 := Iff.rfl

theorem original_mem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (j : Fin m) :
    originalConstraint F root j ∈ constraints F root hk hcycle tables := by
  simp only [constraints, List.mem_append, or_assoc]
  exact Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩)

theorem copied_mem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (j : Fin (F.componentList root).length) :
    copiedConstraint F root tables j ∈ constraints F root hk hcycle tables := by
  simp only [constraints, List.mem_append, or_assoc]
  exact Or.inr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))

theorem coupling_mem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (side : Fin 2) (j : Fin (F.outsideRecords root).length) :
    couplingConstraint F root side j ∈ constraints F root hk hcycle tables := by
  simp only [constraints, List.mem_append, or_assoc]
  fin_cases side
  · exact Or.inr (Or.inr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))))

theorem cover_mem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (j : Fin (F.outsideRecords root).length) :
    coverConstraint F root j ∈ constraints F root hk hcycle tables := by
  simp only [constraints, List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩)))))

theorem optimal_mem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root))
    (he : entry ∈ F.componentOptimalLinks root hk hcycle) :
    optimalConstraint F root entry ∈ constraints F root hk hcycle tables := by
  simp only [constraints, List.mem_append, or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨entry, he, rfl⟩)))))

theorem solution_of_families (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) (a : ∀ z, A (parent F root z))
    (hOriginal : ∀ j, (originalConstraint F root j).Satisfies a)
    (hCopied : ∀ j, (copiedConstraint F root tables j).Satisfies a)
    (hCoupling : ∀ side j, (couplingConstraint F root side j).Satisfies a)
    (hCover : ∀ j, (coverConstraint F root j).Satisfies a)
    (hOptimal : ∀ entry ∈ F.componentOptimalLinks root hk hcycle,
      (optimalConstraint F root entry).Satisfies a) :
    a ∈ (system F root hk hcycle tables).Solutions := by
  apply (ConstraintList.solutions_iff (constraints F root hk hcycle tables) a).mpr
  intro c hc
  simp only [constraints, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact hOriginal j
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact hCopied j
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact hCoupling 0 j
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact hCoupling 1 j
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact hCover j
  · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hc
    exact hOptimal entry he

theorem outside_related_of_solution (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) {a : ∀ z, A (parent F root z)}
    (ha : a ∈ (system F root hk hcycle tables).Solutions)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint ∉ F.componentConstraints root) :
    (F.congruenceAt p).setoid.r (read F root 0 a x.val) (read F root 1 a x.val) := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (F.outsideRecords_complete root x p hp)
  have hall := (ConstraintList.solutions_iff (constraints F root hk hcycle tables) a).mp ha
  have h₀ := (coupling_satisfies_iff F root 0 j a).mp
    (hall _ (coupling_mem F root hk hcycle tables 0 j))
  have h₁ := (coupling_satisfies_iff F root 1 j a).mp
    (hall _ (coupling_mem F root hk hcycle tables 1 j))
  have h := ((F.outsideRecords root).get j).2.setoid.trans h₀
    (((F.outsideRecords root).get j).2.setoid.symm h₁)
  rw [hj] at h
  exact h

theorem initial_read_solution (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    {a : ∀ z, A (parent F root z)}
    (ha : a ∈ (system F root hk hcycle (initialTables F root)).Solutions) :
    read F root 0 a ∈ P.Solutions := by
  have hall := (ConstraintList.solutions_iff (constraints F root hk hcycle (initialTables F root)) a).mp ha
  intro j
  by_cases hj : j ∈ F.componentList root
  · obtain ⟨r, hr⟩ := List.mem_iff_get.mp hj
    have h := (copied_satisfies_iff F root (initialTables F root) r a).mp
      (hall _ (copied_mem F root hk hcycle (initialTables F root) r))
    change (P.constraint ((F.componentList root).get r)).Satisfies (read F root 0 a) at h
    exact hr ▸ h
  · have hright := (original_satisfies_iff F root j a).mp
      (hall _ (original_mem F root hk hcycle (initialTables F root) j))
    rw [if_neg hj] at hright
    apply (P.constraint j).satisfies_of_coordinateForks (F.rectangular j) hright
    intro i
    let x := (P.constraint j).scope i
    by_cases hx : x ∈ F.componentMinVariables root
    · let p : OccurrenceAt P x := OccurrenceAt.argument P j i
      have h := outside_related_of_solution F root hk hcycle (initialTables F root) ha ⟨x, hx⟩ p
        (fun h => hj ((F.mem_componentList root j).mpr h))
      exact (F.congruenceAt p).setoid.symm h
    · rw [read_other F root 0 a hx, read_other F root 1 a hx]
      exact coordinateFork_refl (F.subdirect j) i (a (.inl x))

theorem initial_read_restricted_solution (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (domains : ∀ x, Set (A x)) {a : ∀ z, A (parent F root z)}
    (ha : a ∈ (system F root hk hcycle (initialTables F root)).restrictedSolutions
      (fun z => domains (parent F root z))) : read F root 0 a ∈ P.restrictedSolutions domains := by
  refine ⟨initial_read_solution F root hk hcycle ha.1, ?_⟩
  intro x
  exact castValue_mem_domains domains (parent_rename F root 0 x) (a (rename F root 0 x))
    (ha.2 (rename F root 0 x))

theorem initial_unsatisfiable (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (domains : ∀ x, Set (A x)) (hunsat : P.restrictedSolutions domains = ∅) :
    (system F root hk hcycle (initialTables F root)).restrictedSolutions
      (fun z => domains (parent F root z)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := initial_read_restricted_solution F root hk hcycle domains ha
  rw [hunsat] at h
  exact h

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

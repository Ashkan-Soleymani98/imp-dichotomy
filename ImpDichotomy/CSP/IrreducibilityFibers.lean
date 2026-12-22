import ImpDichotomy.CSP.ProjectedPartitionCoherence

/-!
# Verified fiber-query phase of CheckIrreducibility

The assigned-variable projection, its partitions and its coherence certificate
are computed/proved from actual one-consistent constraint tables and a root
partition. Checking each value uses only the recursive correctness hypothesis
on the resulting strictly smaller fiber instance. The exact original-solution
preservation and rejection statements do not require a supplied coherence
certificate. Maximal-congruence coverage of every irreducibility obstruction
is the separate remaining completeness step.
-/

namespace ImpDichotomy.CSP

variable {n t : ℕ} {D : Type} [DecidableEq D]

namespace ScopedInstance

theorem CoherentPartitionFamily.reroot {X : Type} [DecidableEq X]
    {P : ScopedInstance X D} {F : P.PartitionFamily t} {root : P.vars}
    (h : P.CoherentPartitionFamily F root) (root' : P.vars) : P.CoherentPartitionFamily F root' :=
  fun φ hφ x => (h φ hφ x).trans (h φ hφ root').symm

end ScopedInstance

def propagatedProjection (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) : ScopedInstance (Fin n) D :=
  P.assignedProjection (propagatedPartitionState P hP root F)

def propagatedFamily (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) :
    (propagatedProjection P hP root F).PartitionFamily t :=
  P.assignedFamily (propagatedPartitionState P hP root F)

def propagatedPossibleValues (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t)
    (x : (propagatedProjection P hP root F).vars) (solve : ScopedInstance (Fin n) D → Bool) : Finset D :=
  (propagatedProjection P hP root F).possibleValuesViaFibers (propagatedFamily P hP root F) x solve

def PropagatedFiberOracleCorrect (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t)
    (solve : ScopedInstance (Fin n) D → Bool) : Prop :=
  ∀ (x : (propagatedProjection P hP root F).vars) a
    (ha : a ∈ (propagatedProjection P hP root F).domains x.val),
    solve ((propagatedProjection P hP root F).pinnedFiberInstance
      (propagatedFamily P hP root F) x a ha) = true ↔
      ∃ φ, φ ∈ ((propagatedProjection P hP root F).pinnedFiberInstance
        (propagatedFamily P hP root F) x a ha).Solutions

theorem propagatedPossibleValues_mem_iff (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t)
    (x : (propagatedProjection P hP root F).vars) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : PropagatedFiberOracleCorrect P hP root F solve) (a : D) :
    a ∈ propagatedPossibleValues P hP root F x solve ↔
      ∃ φ ∈ (propagatedProjection P hP root F).Solutions, φ x = a := by
  apply ScopedInstance.mem_possibleValuesViaFibers _ _ x
    ((propagatedPartitionFamily_coherent P hP root F).reroot x) solve (hIH x) a

theorem propagatedFiber_domains_smaller (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) (ht : 2 ≤ t)
    (x y : (propagatedProjection P hP root F).vars) (a : D)
    (ha : a ∈ (propagatedProjection P hP root F).domains x.val) :
    (((propagatedProjection P hP root F).pinnedFiberInstance
      (propagatedFamily P hP root F) x a ha).domains y.val).card <
        ((propagatedProjection P hP root F).domains y.val).card :=
  ScopedInstance.pinnedFiberDomains_card_lt _ _ x a ha ht y

theorem propagatedPossibleValues_preserves_solutions (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t)
    (x : (propagatedProjection P hP root F).vars) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : PropagatedFiberOracleCorrect P hP root F solve)
    {φ : P.vars → D} (hφ : φ ∈ P.Solutions) :
    φ ⟨x.val, (Finset.mem_inter.mp x.property).1⟩ ∈ propagatedPossibleValues P hP root F x solve := by
  apply (propagatedPossibleValues_mem_iff P hP root F x solve hIH _).mpr
  exact ⟨_, P.project_preserves_solution _ hφ, rfl⟩

theorem propagatedPossibleValues_empty_unsatisfiable (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t)
    (x : (propagatedProjection P hP root F).vars) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : PropagatedFiberOracleCorrect P hP root F solve)
    (hempty : propagatedPossibleValues P hP root F x solve = ∅) : ¬ ∃ φ, φ ∈ P.Solutions := by
  rintro ⟨φ, hφ⟩
  have hmem := propagatedPossibleValues_preserves_solutions P hP root F x solve hIH hφ
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

theorem propagatedProjection_subdirect_of_full (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t)
    (solve : ScopedInstance (Fin n) D → Bool) (hIH : PropagatedFiberOracleCorrect P hP root F solve)
    (hfull : ∀ x, propagatedPossibleValues P hP root F x solve =
      (propagatedProjection P hP root F).domains x.val) :
    (propagatedProjection P hP root F).HasSubdirectSolutions := by
  intro x a ha
  apply (propagatedPossibleValues_mem_iff P hP root F x solve hIH a).mp
  rwa [hfull x]

/-- One query for each value of each computed projected current domain,
when those finite tables are constructed once. -/
def propagatedFiberQueryBudget (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) : ℕ :=
  ∑ x : (propagatedProjection P hP root F).vars, ((propagatedProjection P hP root F).domains x.val).card

theorem propagatedFiberQueryBudget_le [Fintype D]
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) :
    propagatedFiberQueryBudget P hP root F ≤ n * Fintype.card D := by
  calc
    propagatedFiberQueryBudget P hP root F ≤
        ∑ _x : (propagatedProjection P hP root F).vars, Fintype.card D :=
      Finset.sum_le_sum (fun _ _ => Finset.card_le_univ _)
    _ = (propagatedProjection P hP root F).vars.card * Fintype.card D := by simp
    _ ≤ n * Fintype.card D := by
      apply Nat.mul_le_mul_right
      simpa using Finset.card_le_univ (propagatedProjection P hP root F).vars

end ImpDichotomy.CSP

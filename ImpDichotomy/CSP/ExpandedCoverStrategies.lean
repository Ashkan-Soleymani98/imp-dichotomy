import ImpDichotomy.CSP.CopiedReductions
import ImpDichotomy.CSP.ScopedDomainConsistency
import ImpDichotomy.CSP.ExpandedDomainRows
import ImpDichotomy.CSP.NativeScopedRestrictions

/-!
# Actual scoped strategies on expanded native covers

Every support row and feasible nullary table is constructed from the
source strategy and actual cover data. Surjectivity of the parent map
ensures proper source steps remain proper. The unused-parent construction
in SurjectiveSimultaneousCovers supplies this property without changing
family satisfiability. Minimality retains each actual source certificate.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r l : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D}

theorem stage_subset_initial (S : ReductionStrategy P w) (j : Fin (S.length + 1)) :
    (S.stages 0).subset (S.stages j) := by
  intro x a ha
  rw [S.initial]
  exact S.stage_subset_original j x ha

def coverStageDomains (S : ReductionStrategy P w) (parent : Y → P.vars)
    (j : Fin (S.length + 1)) : ClosedDomains (X := Y) w :=
  (S.stages j).copy (fun y => (parent y).val)

theorem coverStageDomains_nonempty (S : ReductionStrategy P w) (parent : Y → P.vars)
    (j : Fin (S.length + 1)) :
    ∀ y : Y, ((S.coverStageDomains parent j).domains y).Nonempty :=
  fun y => S.nonempty j (parent y).val (parent y).property

theorem cover_relative_nonempty (S : ReductionStrategy P w) (j : Fin (S.length + 1)) :
    ∀ x : P.vars, ((S.stages 0).relative (S.stages j) x.val).Nonempty := by
  intro x
  obtain ⟨a, ha⟩ := S.nonempty j x.val x.property
  exact ⟨⟨a, S.stage_subset_initial j x.val ha⟩, ha⟩

noncomputable def expandedCoverStrategy (S : ReductionStrategy P w) (parent : Y → P.vars)
    (Q : Heterogeneous.System Y
      (fun y => ((S.stages 0).domains (parent y).val : Set D)) l)
    (hcover : ExpandedCovering (P.domainSystem (S.stages 0)) parent Q)
    (honto : Function.Surjective parent) : ReductionStrategy Q.toScoped w where
  length := S.length
  stages := S.coverStageDomains parent
  initial := rfl
  kinds := S.kinds
  step := fun i => (S.step i).copy (fun y => (parent y).val) (fun y _ => (parent y).property)
  proper := by
    intro i
    apply (S.proper i).copy_of_parent_surjective (fun y => (parent y).val)
    intro x hx
    obtain ⟨y, hy⟩ := honto ⟨x, hx⟩
    exact ⟨y, Finset.mem_univ _, congrArg Subtype.val hy⟩
  oneConsistent := by
    intro j
    apply Q.toScoped_withDomains_oneConsistent (S.coverStageDomains parent j).domains
      (fun y => S.stage_subset_initial j (parent y).val)
    exact hcover.oneConsistentOn (P.domainSystem_scope_injective (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages j) x.val) (S.cover_relative_nonempty j)
      (P.domainSystem_oneConsistentOn _ _ (S.stage_subset_initial j) (S.oneConsistent j))
  nonempty := fun j y _ => S.coverStageDomains_nonempty parent j y
  nullary := by
    apply Q.toScoped_nullaryFeasible_of_rows
    have hrows := hcover.rowsOn (P.domainSystem_scope_injective (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages 0) x.val) (S.cover_relative_nonempty 0)
      (P.domainSystem_rowsOn _ _ (S.stage_subset_initial 0) (S.oneConsistent 0) (S.nonempty 0) S.nullary)
    intro j
    obtain ⟨t, ht, hcoh, _⟩ := hrows j
    exact ⟨t, ht, hcoh⟩

theorem expandedCoverStrategy_minimal (S : ReductionStrategy P w) (hmin : S.IsMinimal)
    (parent : Y → P.vars)
    (Q : Heterogeneous.System Y
      (fun y => ((S.stages 0).domains (parent y).val : Set D)) l)
    (hcover : ExpandedCovering (P.domainSystem (S.stages 0)) parent Q)
    (honto : Function.Surjective parent) : (S.expandedCoverStrategy parent Q hcover honto).IsMinimal :=
  fun i => (hmin i).copy (fun y => (parent y).val) (fun y _ => (parent y).property)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

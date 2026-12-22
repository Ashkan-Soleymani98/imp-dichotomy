import ImpDichotomy.CSP.NormalizedAllWeakenings
import ImpDichotomy.CSP.NumberedCoverIrreducibility
import ImpDichotomy.CSP.NumberedCoverStrategies
import ImpDichotomy.CSP.NativeCrucialEquivalences
import ImpDichotomy.CSP.SatisfiableStrategyConsistency

/-! # Actual finite numbered strategies for an all-weaker formula

The normalized cover retains exactly the literal all-weaker assignment
semantics in every subsequent domain family. Renumbering and conversion
to scoped instances preserve those actual restrictions. An old crucial
witness supplies a final solution; source 6.1 and the full satisfiable
strategy consistency theorem then give actual final cycle consistency
and irreducibility. No new solver hypothesis occurs here.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem numberedCover_restricted_solutions_iff (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (B : ClosedDomains (X := X) w) (hB : (S.stages 0).subset B) :
    (C.numberedSystem.toScoped.withDomains (B.copy (fun y => (C.numberedParent y).val)).domains).Solutions.Nonempty ↔
      (C.system.restrictedSolutions (fun y => (S.stages 0).relative B (C.parent y).val)).Nonempty := by
  have hscoped := C.numberedSystem.toScoped_withDomains_solutions_nonempty_iff
    (B.copy (fun y => (C.numberedParent y).val)).domains
    (fun y => hB (C.numberedParent y).val)
  have hnumbered := C.system.renameVariables_restrictedSolutions_nonempty_iff C.variableNumbering
    (fun y => (S.stages 0).relative B (C.parent y).val)
  exact hscoped.trans hnumbered

variable {n : ℕ} {P : ScopedInstance (Fin n) D}

theorem exists_allWeaker_strategy_presentation (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (selected : Fin P.constraints.length)
    (hafter : ∃ a∈(P.domainSystem (S.stages 0)).solutionsAfterWeakening
      (P.domainOperations (S.stages 0)) selected,
      ∀ x, a x∈(S.stages 0).relative (S.stages (Fin.last S.length)) x.val) :
    ∃ C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)),
      ∃ honto : Function.Surjective C.parent,
      (∀ E : ∀ x : P.vars, Set ((S.stages 0).domains x.val : Set D),
        (C.system.restrictedSolutions (fun y => E (C.parent y))).Nonempty ↔
          ∃ a∈(P.domainSystem (S.stages 0)).solutionsAfterWeakening
            (P.domainOperations (S.stages 0)) selected, ∀ x, a x∈E x) ∧
      (C.numberedSystem.toScoped.withDomains
        ((S.numberedCoverStrategy C honto).stages (Fin.last S.length)).domains).Solutions.Nonempty ∧
      (C.numberedSystem.toScoped.withDomains
        ((S.numberedCoverStrategy C honto).stages (Fin.last S.length)).domains).IsCycleConsistent ∧
      (C.numberedSystem.toScoped.withDomains
        ((S.numberedCoverStrategy C honto).stages (Fin.last S.length)).domains).IsIrreducible := by
  obtain ⟨C,honto,hsem⟩ := (P.domainSystem (S.stages 0)).exists_normalized_allWeaker_expanded_cover
    (P.domainOperations (S.stages 0)) (P.domainSystem_compatible (S.stages 0) htables)
    (P.domainSystem_scope_injective (S.stages 0)) selected
  let T := S.numberedCoverStrategy C honto
  have hsat : (C.numberedSystem.toScoped.withDomains
      (T.stages (Fin.last S.length)).domains).Solutions.Nonempty := by
    apply (S.numberedCover_restricted_solutions_iff C (S.stages (Fin.last S.length))
      (S.stage_subset_initial (Fin.last S.length))).mpr
    exact (hsem _).mpr hafter
  have hcons := T.consistency_at_stage_of_final_solution
    (S.numberedCoverStrategy_minimal hS C honto) hw hr
    (S.numberedCoverStrategy_constraints_closed C)
    (S.numberedCoverStrategy_cycle hcycle C)
    (S.numberedCoverStrategy_irreducible hcycle hirr C) hsat (Fin.last S.length)
  exact ⟨C,honto,hsem,hsat,hcons⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

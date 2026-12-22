import ImpDichotomy.CSP.SmallDomainBase
import ImpDichotomy.CSP.ScopedDomainSystems

/-! # The singleton-domain branch of the strategy induction

Actual one-consistency, nonempty declared domains and the retained
nullary guard give a solution when every final domain has size at most
one. Thus a crucial instance has an actual final domain of size at least
two, including in the presence of unused names or zero variables.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem final_solution_of_maxDomainSize_le_one (S : ReductionStrategy P w)
    (hsmall : (P.withDomains (S.stages (Fin.last S.length)).domains).maxDomainSize≤1) :
    (P.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty := by
  apply ((P.withDomains (S.stages (Fin.last S.length)).domains).solutions_nonempty_iff_of_maxDomainSize_le_one hsmall).mpr
  refine ⟨?_,S.nonempty (Fin.last S.length)⟩
  intro c hc
  exact admissibleTable_nonempty_of_oneConsistent
    (S.oneConsistent (Fin.last S.length)) (S.nonempty (Fin.last S.length)) S.nullary c hc

theorem exists_final_domain_card_two_of_unsatisfiable (S : ReductionStrategy P w)
    (hunsat : ¬(P.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty) :
    ∃ x∈P.vars, 2≤((S.stages (Fin.last S.length)).domains x).card := by
  by_contra h
  push_neg at h
  apply hunsat
  apply S.final_solution_of_maxDomainSize_le_one
  apply Finset.sup_le
  intro x hx
  exact Nat.le_of_lt_succ (h x hx)

theorem exists_final_domain_card_two_of_crucial (S : ReductionStrategy P w)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected) :
    ∃ x∈P.vars, 2≤((S.stages (Fin.last S.length)).domains x).card := by
  apply S.exists_final_domain_card_two_of_unsatisfiable
  rintro ⟨φ,hφ⟩
  let a : ∀ x : P.vars, ((S.stages 0).domains x.val : Set D) := fun x =>
    ⟨φ x,by rw [S.initial]; exact S.stage_subset_original (Fin.last S.length) x.val (hφ.1 x)⟩
  have ha : a∈(P.domainSystem (S.stages 0)).restrictedSolutions
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) :=
    (P.domainSystem_restrictedSolutions_iff (S.stages 0) (S.stages (Fin.last S.length)) a).mpr hφ
  rw [hcr.unsatisfiable] at ha
  exact ha

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

import ImpDichotomy.CSP.NonlinearInductionHypotheses

/-! # Following an actual nonlinear strategy below a strictly smaller rank

Every invocation of the explicit smaller-instance hypothesis has a
checked rank bound. The full proved Lemma 8.6 transports cycle consistency
and irreducibility between the actual satisfiable strategy stages.
Unused variables are pruned, so steps proper only there cause no false
strict-descent assertion; actual minimality gives the needed nonincrease.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}
  {P : ScopedInstance (Fin n) D}

theorem active_final_solution_of_smaller_IH (S : ReductionStrategy P w)
    (hmin : S.IsMinimal) (hnonlinear : ∀ i,S.kinds i≠.linear)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (bound : ℕ)
    (hbound : DomainProfile.domainRank P.pruneUnused.vars (S.stages 0).domains < bound)
    (hIH : SmallerNonlinearIH w bound)
    (hcycle : (P.pruneUnused.withDomains (S.stages 0).domains).IsCycleConsistent)
    (hirr : (P.pruneUnused.withDomains (S.stages 0).domains).IsIrreducible)
    (hsat : (P.pruneUnused.withDomains (S.stages 0).domains).Solutions.Nonempty) :
    (P.pruneUnused.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty := by
  have hstate : ∀ i : Fin (S.length+1),
      (P.pruneUnused.withDomains (S.stages i).domains).Solutions.Nonempty ∧
      (P.pruneUnused.withDomains (S.stages i).domains).IsCycleConsistent ∧
      (P.pruneUnused.withDomains (S.stages i).domains).IsIrreducible := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨hsat,hcycle,hirr⟩
    | succ i ih =>
      let Q := P.pruneUnused.withDomains (S.stages i.castSucc).domains
      have hstep : IsMinimalReductionOfType Q (S.kinds i) (S.stages i.castSucc) (S.stages i.succ) :=
        (hmin i).pruneUnused
      have hsmall : DomainProfile.domainRank Q.vars (S.stages i.castSucc).domains < bound :=
        (S.active_profileRank_le_initial hmin hw hr i.castSucc).trans_lt hbound
      have hne : (Q.withDomains (S.stages i.succ).domains).NonemptyDomains :=
        fun x hx => S.nonempty i.succ x (P.activeVariables_subset hx)
      have hone : (Q.withDomains (S.stages i.succ).domains).IsOneConsistent := S.oneConsistent i.succ
      have hnext := hIH Q (S.stages i.castSucc) (S.stages i.succ) (S.kinds i)
        hsmall (hnonlinear i) hstep.1 rfl htables ih.2.1 ih.2.2 hne hone ih.1
      have hcons := hstep.consistency_of_solutions rfl hw hr htables ih.2.1 ih.2.2 hnext
      exact ⟨hnext,hcons⟩
  exact (hstate (Fin.last S.length)).1

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

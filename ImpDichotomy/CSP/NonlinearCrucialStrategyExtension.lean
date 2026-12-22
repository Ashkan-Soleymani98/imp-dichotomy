import ImpDichotomy.CSP.WeakenedStrategyPresentations
import ImpDichotomy.CSP.PCMutualInduction
import ImpDichotomy.CSP.StrategyExtensions

/-! # The actual nonlinear strategy extension in source 9.8

The all-weaker formula receives its own actual finite numbered strategy.
Its final instance is satisfiable, cycle consistent and irreducible. The
proved nonlinear induction step is applied to the literal copied next
reduction, at exactly the same current domain-profile rank. Its solution
is transported back through the exact all-weaker semantics. Hence the
selected original constraint remains crucial in a longer minimal
strategy with a strictly smaller final profile.

Only the precise mutual hypotheses used by the proved 9.7 step remain
explicit; no solution-preservation or formula-transport principle is a
premise of this theorem.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_smaller_nonlinear_crucial_extension
    (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected)
    {kind : ReductionKind} (B : ClosedDomains (X := Fin n) w) (hkind : kind≠.linear)
    (hmin : IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (h98 : SmallerOneStepCriticalityIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains)) :
    ∃ T : ReductionStrategy P w, T.IsMinimal ∧ T.length=S.length+1 ∧
      T.stages (Fin.last T.length)=B ∧
      DomainProfile.domainRank P.vars (T.stages (Fin.last T.length)).domains <
        DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains ∧
      (P.domainSystem (S.stages 0)).IsCrucialConstraint
        (P.domainOperations (S.stages 0))
        (fun x => (S.stages 0).relative (T.stages (Fin.last T.length)) x.val) selected := by
  classical
  obtain ⟨C,honto,hsem,hsat,hcyc,hirred⟩ := S.exists_allWeaker_strategy_presentation hS hw hr
    htables hcycle hirr selected hcr.weakened_solution
  let parent := fun y => (C.numberedParent y).val
  let Ac := (S.stages (Fin.last S.length)).copy parent
  let Bc := B.copy parent
  let Q := C.numberedSystem.toScoped.withDomains Ac.domains
  have hcopy : IsMinimalReductionOfType Q kind Ac Bc :=
    hmin.copy parent (fun y _ => (C.numberedParent y).property)
  have hBinitial : (S.stages 0).subset B :=
    fun x a ha => S.stage_subset_initial (Fin.last S.length) x (hmin.1.1 x ha)
  have hBrel : ∀ x : P.vars, ((S.stages 0).relative B x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨⟨a,hBinitial x.val ha⟩,ha⟩
  have hnative : C.numberedSystem.IsOneConsistentOn
      (fun y => (S.stages 0).relative B (C.numberedParent y).val) :=
    C.numbered_cover.oneConsistentOn (P.domainSystem_scope_injective (S.stages 0))
      (fun x => (S.stages 0).relative B x.val) hBrel
      (P.domainSystem_oneConsistentOn (S.stages 0) B hBinitial hone)
  have honeQ : (Q.withDomains Bc.domains).IsOneConsistent :=
    C.numberedSystem.toScoped_withDomains_oneConsistent Bc.domains
      (fun y => hBinitial (parent y)) hnative
  have hneQ : (Q.withDomains Bc.domains).NonemptyDomains :=
    fun y _ => hne (parent y) (C.numberedParent y).property
  have hrank : DomainProfile.domainRank Q.vars Ac.domains=
      DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains :=
    S.numberedCoverStrategy_profileRank C honto (Fin.last S.length)
  have h97Q : SmallerNonlinearIH w (DomainProfile.domainRank Q.vars Ac.domains) := by
    rw [hrank]
    exact h97
  have h98Q : SmallerOneStepCriticalityIH w (DomainProfile.domainRank Q.vars Ac.domains) := by
    rw [hrank]
    exact h98
  have h96Q : EarlierConnectedCoverIH w (DomainProfile.domainRank Q.vars Ac.domains) := by
    rw [hrank]
    exact h96
  have hnext : (Q.withDomains Bc.domains).Solutions.Nonempty :=
    hcopy.1.solution_of_nonlinear_mutual_IH hkind rfl hw hr
      (S.numberedCoverStrategy_constraints_closed C) hcyc hirred hsat honeQ hneQ h97Q h98Q h96Q
  have hCnext : (C.system.restrictedSolutions
      (fun y => (S.stages 0).relative B (C.parent y).val)).Nonempty :=
    (S.numberedCover_restricted_solutions_iff C B hBinitial).mp hnext
  obtain ⟨α,hafter,hα⟩ := (hsem (fun x => (S.stages 0).relative B x.val)).mp hCnext
  let T := S.extend kind B hmin.1 hproper hone hne
  have hfinal : T.stages (Fin.last T.length)=B := S.extend_last_stage kind B hmin.1 hproper hone hne
  refine ⟨T,S.extend_isMinimal hS kind B hmin.1 hproper hone hne hmin,rfl,hfinal,?_,?_⟩
  · rw [hfinal]
    exact hmin.domainRank_lt hproper hw hr
  · refine ⟨hcr.no_dummy,?_,⟨α,hafter,?_⟩⟩
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hold : a∈(P.domainSystem (S.stages 0)).restrictedSolutions
          (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) := by
        refine ⟨ha.1,?_⟩
        intro x
        have hx : (a x).val∈(T.stages (Fin.last T.length)).domains x.val := ha.2 x
        rw [hfinal] at hx
        exact hmin.1.1 x.val hx
      rw [hcr.unsatisfiable] at hold
      exact hold
    · intro x
      change (α x).val∈(T.stages (Fin.last T.length)).domains x.val
      rw [hfinal]
      exact hα x

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

import ImpDichotomy.CSP.StrategyCriticalityInductionHypotheses
import ImpDichotomy.CSP.NonlinearCrucialStrategyExtension
import ImpDichotomy.CSP.NextNonlinearOrLinearKernel
import ImpDichotomy.CSP.SingletonStrategySolutions
import ImpDichotomy.CSP.CrucialCriticality

/-! # The complete source 9.8 induction step

The singleton case is impossible for a crucial strategy. The actual
four-case algebra theorem and next-step constructions give a proper
minimal nonlinear step or a proper linear kernel. Both branches build
an actual longer strategy, retain cruciality and strictly lower the
final profile. The precise smaller-final-strategy hypothesis then gives
the parallelogram property. Criticality itself follows directly from
actual cruciality. The global simultaneous induction is still required.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous Relations

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem criticality_of_mutual_IH (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (h98 : SmallerOneStepCriticalityIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (hstrategy : SmallerStrategyCriticalityIH w
      (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains)) :
    IsCritical (fun i => (P.domainOperations (S.stages 0))
      (((P.domainSystem (S.stages 0)).constraint selected).scope i))
      ((P.domainSystem (S.stages 0)).constraint selected).relation ∧
    HasParallelogramProperty ((P.domainSystem (S.stages 0)).constraint selected).relation := by
  classical
  letI : ∀ x : P.vars, Nonempty ((S.stages 0).domains x.val : Set D) := fun x =>
    ⟨⟨(S.nonempty 0 x.val x.property).choose,(S.nonempty 0 x.val x.property).choose_spec⟩⟩
  have hcritical := hcr.isCritical (P.domainSystem_scope_injective (S.stages 0) selected)
    (P.domainSystem_compatible (S.stages 0) htables selected)
  refine ⟨hcritical,?_⟩
  have hsmall : ∀ T : ReductionStrategy P w, T.IsMinimal →
      DomainProfile.domainRank P.vars (T.stages (Fin.last T.length)).domains <
        DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains →
      (P.domainSystem (T.stages 0)).IsCrucialConstraint
        (P.domainOperations (T.stages 0))
        (fun x => (T.stages 0).relative (T.stages (Fin.last T.length)) x.val) selected →
      HasParallelogramProperty ((P.domainSystem (T.stages 0)).constraint selected).relation :=
    fun T hT hrank hTcr => hstrategy P T hT hrank htables hcycle hirr selected hTcr
  rcases S.exists_next_nonlinear_or_linear_kernel hw hr htables hcycle
      (S.exists_final_domain_card_two_of_crucial selected hcr) with
      ⟨kind,hkind,B,hmin,hproper,hone,hne⟩ | ⟨hno,hnc,hproper⟩
  · obtain ⟨T,hTmin,_,_,hrank,hTcr⟩ := S.exists_smaller_nonlinear_crucial_extension hS hw hr
      htables hcycle hirr selected hcr B hkind hmin hproper hone hne h97 h98 h96
    have hzero := T.initial_stage_eq S
    have hTcr' : (P.domainSystem (T.stages 0)).IsCrucialConstraint
        (P.domainOperations (T.stages 0))
        (fun x => (T.stages 0).relative (T.stages (Fin.last T.length)) x.val) selected :=
      Eq.mp (congrArg (fun C : ClosedDomains (X := Fin n) w =>
        (P.domainSystem C).IsCrucialConstraint (P.domainOperations C)
          (fun x => C.relative (T.stages (Fin.last T.length)) x.val) selected) hzero.symm) hTcr
    have hpara := hsmall T hTmin hrank hTcr'
    rw [hzero] at hpara
    exact hpara
  · exact S.parallelogram_of_linear_case_and_smaller_IH hS hw hr selected hcr htables
      hno hnc hproper hsmall

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

import ImpDichotomy.CSP.LinearCrucialStrategyExtension
import ImpDichotomy.CSP.StrategyInitialIdentities

/-! # The linear case of the precise smaller-final-profile 9.8 induction

The smaller-strategy hypothesis is the literal induction hypothesis for
the same native cruciality conclusion. The constructed longer strategy
has a proved strictly smaller final profile, and equality of its initial
closed domains identifies the actual typed ambient carriers.
The full simultaneous induction, including the nonlinear case, remains
to be supplied by its well-founded assembly.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem parallelogram_of_linear_case_and_smaller_IH
    (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected)
    (htables : ∀ d∈P.constraints, IsSubuniverse (powerOperation w) (d.table : Set (d.scope → D)))
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter ((S.stages (Fin.last S.length)).operation x))
    (hproper : ∃ x∈P.vars, linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (hIH : ∀ T : ReductionStrategy P w, T.IsMinimal →
      DomainProfile.domainRank P.vars (T.stages (Fin.last T.length)).domains <
        DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains →
      (P.domainSystem (T.stages 0)).IsCrucialConstraint
        (P.domainOperations (T.stages 0))
        (fun x => (T.stages 0).relative (T.stages (Fin.last T.length)) x.val) selected →
      HasParallelogramProperty ((P.domainSystem (T.stages 0)).constraint selected).relation) :
    HasParallelogramProperty ((P.domainSystem (S.stages 0)).constraint selected).relation := by
  classical
  change HasParallelogramProperty (S.coordinateTable (P.constraints.get selected))
  intro free _
  by_contra hnot
  have hnotFin : ¬ParallelogramAt (S.coordinateTable (P.constraints.get selected))
      (free.toFinset : Set (P.constraints.get selected).scope) := by
    simpa only [Set.coe_toFinset] using hnot
  obtain ⟨T,hTmin,_,hrank,hTcr⟩ := S.exists_smaller_linear_crucial_extension hS hw hr selected hcr
    htables hno hnc hproper free.toFinset hnotFin
  have hzero := T.initial_stage_eq S
  have hTcr' : (P.domainSystem (T.stages 0)).IsCrucialConstraint
      (P.domainOperations (T.stages 0))
      (fun x => (T.stages 0).relative (T.stages (Fin.last T.length)) x.val) selected := by
    exact Eq.mp (congrArg (fun C : ClosedDomains (X := X) w =>
      (P.domainSystem C).IsCrucialConstraint (P.domainOperations C)
        (fun x => C.relative (T.stages (Fin.last T.length)) x.val) selected) hzero.symm) hTcr
  have hpara := hIH T hTmin hrank hTcr'
  rw [hzero] at hpara
  exact hnot (hpara free)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

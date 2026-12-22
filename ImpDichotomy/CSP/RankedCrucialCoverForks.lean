import ImpDichotomy.CSP.CrucialCoverForks
import ImpDichotomy.CSP.ScopedCrucialFeasibility

/-!
# The literal source-9.6 state fork data needs only the smaller final IH

The actual proper minimal step proves the final profile strictly smaller
than the current bound. Original disconnected cruciality proves the
feasible-nullary guard. Thus all fork data at every actual normalized
cover follow from the precise smaller-final one-step 9.8 IH; neither
additional feasibility nor a cover classification principle is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

open Algebra AlgebraicReductions ScopedInstance

variable {n r bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}
  (S : CrucialCoverState (P.domainSystem A) (P.domainOperations A) (fun x => A.relative T x.val))

theorem forkData_of_ranked_not_connected
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hbound : DomainProfile.domainRank P.vars A.domains≤bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (F : ForkData (P.domainSystem A) (P.domainOperations A))
    (hcr : (P.domainSystem A).IsCrucial (P.domainOperations A) (fun x => A.relative T x.val))
    (hnot : ¬F.IsConnected) (hIH : SmallerOneStepCriticalityIH w bound) :
    ForkData S.cover.system (fun y => P.domainOperations A (S.cover.parent y)) :=
  S.forkData_of_smaller_IH hmin hproper hA ((hmin.domainRank_lt hproper hw hr).trans_le hbound)
    hne hone hcycle hirr (nullaryFeasible_of_crucial_forks_not_connected F hcr hnot) hIH

end ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

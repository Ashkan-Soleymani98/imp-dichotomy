import ImpDichotomy.CSP.StrategyCriticalityInductionStep
import ImpDichotomy.CSP.NativeOneStepCriticalityCorollary

/-! # Strategy-based mutual induction steps for source 9.7 and 9.8

The actual native one-step criticality interface is derived from the
same smaller-final-strategy hypothesis. Both induction steps therefore
retain only the source's smaller-initial nonlinear hypothesis,
smaller-final strategy-criticality hypothesis, and earlier connected
cover hypothesis. No independent native criticality assumption remains.
The well-founded assembly and the actual connected-cover proof are still
required to obtain unconditional theorems.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem HasReductionType.solution_of_strategy_mutual_IH
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hred : HasReductionType P kind A B) (hkind : kind≠.linear)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hone : (P.withDomains B.domains).IsOneConsistent) (hne : (P.withDomains B.domains).NonemptyDomains)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars A.domains))
    (h98 : SmallerStrategyCriticalityIH w (DomainProfile.domainRank P.vars A.domains))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.vars A.domains)) :
    (P.withDomains B.domains).Solutions.Nonempty :=
  hred.solution_of_nonlinear_mutual_IH hkind hA hw hr htables hcycle hirr hsat hone hne
    h97 h98.oneStep h96

namespace ReductionStrategy

theorem criticality_of_strategy_mutual_IH
    {P : ScopedInstance (Fin n) D} (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (h98 : SmallerStrategyCriticalityIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains)) :
    IsCritical (fun i => (P.domainOperations (S.stages 0))
      (((P.domainSystem (S.stages 0)).constraint selected).scope i))
      ((P.domainSystem (S.stages 0)).constraint selected).relation ∧
    HasParallelogramProperty ((P.domainSystem (S.stages 0)).constraint selected).relation :=
  S.criticality_of_mutual_IH hS hw hr htables hcycle hirr selected hcr h97 h98.oneStep h96 h98

end ReductionStrategy
end ImpDichotomy.CSP.ScopedInstance

import ImpDichotomy.CSP.LinearCriticalityInduction

/-! # The exact smaller-final-strategy hypothesis of source 9.8

This is an unresolved well-founded induction hypothesis, not an axiom.
It quantifies over actual finite scoped instances and actual minimal
strategies, and its cruciality and parallelogram conclusions use the
literal original-domain native tables.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

def SmallerStrategyCriticalityIH (w : (Fin r → D) → D) (bound : ℕ) : Prop :=
  ∀ {n : ℕ} (P : ScopedInstance (Fin n) D) (S : ReductionStrategy P w), S.IsMinimal →
    DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains < bound →
    (∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) →
    P.IsCycleConsistent → P.IsIrreducible →
    ∀ selected : Fin P.constraints.length,
    (P.domainSystem (S.stages 0)).IsCrucialConstraint (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected →
    HasParallelogramProperty ((P.domainSystem (S.stages 0)).constraint selected).relation

end ImpDichotomy.CSP.ScopedInstance

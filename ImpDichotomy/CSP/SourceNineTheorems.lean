import ImpDichotomy.CSP.SourceNineConnectedCoverStep

/-!
# Unconditional source Section 9 preservation, criticality and connected covers

The actual connected-cover construction discharges the last input to
joint strong induction. All earlier/smaller hypotheses are obtained by
that induction, rather than supplied by callers. The resulting statements
concern literal finite scoped/native instances, actual one-of-four domain
reductions, actual minimal strategies and actual expanded coverings.
No claim about machine implementation or polynomial running time occurs.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ} {v : (Fin k → D) → D}

theorem sourceNine_joint_bounds (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k) :
    ∀ bound,SmallerNonlinearIH v (bound+1) ∧ SmallerStrategyCriticalityIH v (bound+1) :=
  sourceNine_joint_bounds_of_connected_cover_steps hw (by omega)
    (earlierConnectedCoverIH_of_strict_mutual_IH hw hk)

theorem sourceNine_nonlinear_bounds (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (bound : ℕ) : SmallerNonlinearIH v bound :=
  SmallerNonlinearIH.mono (sourceNine_joint_bounds hw hk bound).1 (Nat.le_succ _)

theorem sourceNine_criticality_bounds (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (bound : ℕ) : SmallerStrategyCriticalityIH v bound :=
  SmallerStrategyCriticalityIH.mono (sourceNine_joint_bounds hw hk bound).2 (Nat.le_succ _)

theorem sourceNine_connected_cover_bounds (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (bound : ℕ) : EarlierConnectedCoverIH v bound :=
  earlierConnectedCoverIH_of_strict_mutual_IH hw hk bound
    (sourceNine_nonlinear_bounds hw hk bound) (sourceNine_criticality_bounds hw hk bound)

variable {n : ℕ} {P : ScopedInstance (Fin n) D}

theorem HasReductionType.solution_of_nonlinear
    {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) v}
    (hred : HasReductionType P kind A B) (hkind : kind≠.linear)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation v) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hone : (P.withDomains B.domains).IsOneConsistent) (hne : (P.withDomains B.domains).NonemptyDomains) :
    (P.withDomains B.domains).Solutions.Nonempty := by
  exact (sourceNine_joint_bounds hw hk (DomainProfile.domainRank P.vars A.domains)).1
    P A B kind (Nat.lt_succ_self _) hkind hred hA htables hcycle hirr hne hone hsat

namespace ReductionStrategy

theorem criticality_and_parallelogram
    (S : ReductionStrategy P v) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation v) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (selected : Fin P.constraints.length)
    (hcr : (P.domainSystem (S.stages 0)).IsCrucialConstraint
      (P.domainOperations (S.stages 0))
      (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) selected) :
    IsCritical (fun i => (P.domainOperations (S.stages 0))
      (((P.domainSystem (S.stages 0)).constraint selected).scope i))
      ((P.domainSystem (S.stages 0)).constraint selected).relation ∧
    HasParallelogramProperty ((P.domainSystem (S.stages 0)).constraint selected).relation :=
  S.criticality_of_strategy_mutual_IH hS hw (by omega) htables hcycle hirr selected hcr
    (sourceNine_nonlinear_bounds hw hk _) (sourceNine_criticality_bounds hw hk _)
    (sourceNine_connected_cover_bounds hw hk _)

end ReductionStrategy
end ImpDichotomy.CSP.ScopedInstance

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance Relations

variable {D : Type} [Fintype D] [DecidableEq D] {n m k : ℕ}
    {v : (Fin k → D) → D} {A B : ClosedDomains (X := Fin n) v}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem exists_connected_nonsubdirect_cover
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hP : P.PreservedBy (fun x => A.operation x))
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hne : ∀ x,(B.domains x).Nonempty) (hone : P.IsOneConsistentOn (A.relative B))
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B))
    (F : ForkData P (fun x => A.operation x)) (hnot : ¬F.IsConnected) :
    ∃ C : NormalizedExpandedCover P (fun x => A.operation x),
      C.system.IsCrucial (fun y => A.operation (C.parent y)) (fun y => A.relative B (C.parent y)) ∧
      Nonempty (NonSubdirectLinkedConnectedSelection C.system (fun y => A.operation (C.parent y))) :=
  sourceNine_connected_cover_bounds hw hk (DomainProfile.domainRank P.toScoped.vars A.domains)
    A B P hinj hP kind hmin hproper le_rfl hne hone hcycle hirr hcr F hnot

end ImpDichotomy.CSP.Heterogeneous

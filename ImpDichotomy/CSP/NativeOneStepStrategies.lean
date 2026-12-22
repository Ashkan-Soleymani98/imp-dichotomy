import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.StrategyExtensions
import ImpDichotomy.CSP.NativeScopedPaths
import ImpDichotomy.CSP.NativeScopedRestrictions
import ImpDichotomy.CSP.ExpandedDomainRows
import ImpDichotomy.CSP.CrucialCoverStates
import ImpDichotomy.CSP.MinimalDomainProfiles

/-! # Actual minimal one-step strategies on arbitrary finite native names

A disconnected crucial system has at least two constraints. Weakening
another constraint supplies a literal row in each original table, hence
the actual nullary-feasibility guard. The initial strategy and the supplied
minimal step retain exactly the original and final domains and rank.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r→D)→D} {A B : ClosedDomains (X := X) w}
    {P : System X (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem exists_oneStep_minimal_strategy_of_crucial_disconnected
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => A.relative B x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent)
    (hcr : P.IsCrucial (fun x => A.operation x) (fun x => A.relative B x))
    (F : ForkData P (fun x => A.operation x)) (hnot : ¬F.IsConnected) :
    ∃ S : ReductionStrategy P.toScoped w,S.IsMinimal ∧ S.length=1 ∧
      S.stages 0=A ∧ S.stages (Fin.last S.length)=B ∧
      S.profileRank (Fin.last S.length)=DomainProfile.domainRank P.toScoped.vars B.domains := by
  classical
  have hmultiple : 2 ≤ m := by
    by_contra hsmall
    apply hnot
    intro j s
    have heq : j=s := Fin.ext (by have hj := j.isLt; have hs := s.isLt; omega)
    subst s
    exact .refl
  have hrows (j : Fin m) : (P.constraint j).relation.Nonempty := by
    obtain ⟨s,_,hs⟩ := Finset.exists_mem_ne (s := Finset.univ)
      (by simpa only [Finset.card_univ,Fintype.card_fin] using (show 1 < m by omega)) j
    obtain ⟨a,ha,_⟩ := (hcr.constraint s).weakened_solution
    exact ⟨_,ha.1 j hs.symm⟩
  have hnull : P.toScoped.NullaryFeasible := by
    apply P.toScoped_nullaryFeasible_of_rows
    intro j
    obtain ⟨t,ht⟩ := hrows j
    exact ⟨t,ht,(P.constraint j).coherentTuple_of_scope_injective (hinj j) t⟩
  have hAne : P.toScoped.NonemptyDomains := by
    intro x _
    obtain ⟨a,ha⟩ := hBne x
    exact ⟨a,hmin.1.1 x ha⟩
  have honeA : P.toScoped.IsOneConsistent :=
    P.toScoped_oneConsistent (System.oneConsistentOn_univ_of_pathCycle hcycle)
  let S0 := P.toScoped.initialStrategy A rfl honeA hAne hnull
  have honeB := P.toScoped_withDomains_oneConsistent B.domains hmin.1.1 hone
  have hBneRaw : (P.toScoped.withDomains B.domains).NonemptyDomains := fun x _ => hBne x
  let S := S0.extend kind B hmin.1 hproper honeB hBneRaw
  have hS : S.IsMinimal := S0.extend_isMinimal
    (P.toScoped.initialStrategy_minimal A rfl honeA hAne hnull) kind B
    hmin.1 hproper honeB hBneRaw hmin
  have hfinal : S.stages (Fin.last S.length)=B :=
    S0.extend_last_stage kind B hmin.1 hproper honeB hBneRaw
  refine ⟨S,hS,rfl,rfl,hfinal,?_⟩
  change DomainProfile.domainRank P.toScoped.vars (S.stages (Fin.last S.length)).domains=_
  rw [hfinal]

end ImpDichotomy.CSP.Heterogeneous

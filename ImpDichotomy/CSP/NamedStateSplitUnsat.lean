import ImpDichotomy.CSP.NamedCoverSourceStrategies
import ImpDichotomy.CSP.NativeSplitUnsatCases
import ImpDichotomy.CSP.SplitThreeCopyInduction
import ImpDichotomy.CSP.InductionHypothesisBounds
import ImpDichotomy.CSP.ConcreteCoverBranchAssembly

/-! # Every actual named-state T2 move is unsatisfiable at the smaller rank

The original one-step strategy is copied through the literal state's onto
parent. Minimality gives strict original final-rank decrease. Actual 9.9
then proves both key-family replacement obligations, and the four native
minimal-domain cases prove the literal split system unsatisfiable.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

open Algebra AlgebraicReductions ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m bound : ℕ} {w : (Fin r→D)→D} {A B : ClosedDomains (X := X) w}
    {P : System X (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem splitUnsatisfiable_of_ranked_earlier_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => A.relative B x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (fun x => A.relative B x))
    (F : ForkData P (fun x => A.operation x)) (hnot : ¬F.IsConnected)
    (h97 : SmallerNonlinearIH w bound)
    (N : NamedCrucialCoverState P (fun x => A.operation x) (fun x => A.relative B x)) :
    N.SplitUnsatisfiable := by
  classical
  obtain ⟨source,hSource,_,_,hSourceFinal,hSourceRank⟩ :=
    exists_oneStep_minimal_strategy_of_crucial_disconnected hmin hproper hBne hone hinj hcycle hcr F hnot
  obtain ⟨T,hT,hTfinal,hTrank,hCurrentCycle,hCurrentIrreducible⟩ :=
    N.exists_copied_source_strategy source hSource hSourceFinal hinj hcycle hirr
  have hsmall : T.profileRank (Fin.last T.length)<bound := by
    rw [hTrank,hSourceRank]
    exact (hmin.domainRank_lt hproper hw hr).trans_le hbound
  have h97T : SmallerNonlinearIH w (T.profileRank (Fin.last T.length)+1) :=
    SmallerNonlinearIH.mono h97 (Nat.succ_le_of_lt hsmall)
  let Acurrent := A.copy N.state.cover.parent
  let Bcurrent := B.copy N.state.cover.parent
  have hminCurrent : IsMinimalReductionOfType N.system.toScoped kind Acurrent Bcurrent :=
    hmin.copy N.state.cover.parent (fun _ _ => Finset.mem_univ _)
  have hunsat : N.system.restrictedSolutions (fun y => Acurrent.relative Bcurrent y)=∅ :=
    (N.state.crucial.constraint (Classical.choice N.state.crucial.nonempty)).unsatisfiable
  intro x p q _ _ hnadj _
  let E : Finset (Acurrent.domains x : Set D) := (Acurrent.relative Bcurrent x).toFinset
  have hE : Acurrent.relative Bcurrent x=(↑E : Set (Acurrent.domains x : Set D)) := by
    simp only [E,Set.coe_toFinset]
  have hET : {a : (Acurrent.domains x : Set D) |
      a.val∈(T.stages (Fin.last T.length)).domains x}=↑E := by
    rw [hTfinal]
    exact hE
  have hcopies := N.forks.split_selectedThreeCopyUnsat_of_strategy (A := Acurrent)
    T hT N.state.cover.normalized.scope_injective hCurrentCycle hCurrentIrreducible
    p q E hET hw hr h97T
  have hfinalDomains : (fun y => {a : (Acurrent.domains y : Set D) |
      a.val∈(T.stages (Fin.last T.length)).domains y})=(fun y => Acurrent.relative Bcurrent y) := by
    rw [hTfinal]
    rfl
  rw [hfinalDomains] at hcopies
  exact N.forks.split_unsatisfiable_of_minimal_threeCopyUnsat hminCurrent
    N.state.cover.normalized.scope_injective hw hr p q E hE hunsat hnadj hcopies.1 hcopies.2

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

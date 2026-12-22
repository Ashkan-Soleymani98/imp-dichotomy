import ImpDichotomy.CSP.NativeOneStepStrategies
import ImpDichotomy.CSP.NamedCrucialCoverMoves
import ImpDichotomy.CSP.NativeCoverStrategyRanks
import ImpDichotomy.CSP.NativeCoverIrreducibility

/-! # Actual source strategies in every named crucial cover state

The literal onto parent copies all stages, their minimality and the exact
source-final rank. The original cycle consistency and irreducibility
give the actual state's initial consistency independently of final SAT.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r→D)→D} {A B : ClosedDomains (X := X) w}
    {P : System X (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem exists_copied_source_strategy
    (N : NamedCrucialCoverState P (fun x => A.operation x) (fun x => A.relative B x))
    (source : ReductionStrategy P.toScoped w) (hsource : source.IsMinimal)
    (hfinal : source.stages (Fin.last source.length)=B)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) :
    ∃ T : ReductionStrategy N.system.toScoped w,T.IsMinimal ∧
      T.stages (Fin.last T.length)=B.copy N.state.cover.parent ∧
      T.profileRank (Fin.last T.length)=source.profileRank (Fin.last source.length) ∧
      N.system.IsPathCycleConsistent ∧ N.system.toScoped.IsIrreducible := by
  let T := source.nativeCoverStrategy N.state.cover.parent N.system N.state.cover.covering
    hinj N.state.parent_surjective
  have hT := source.nativeCoverStrategy_minimal hsource N.state.cover.parent N.system
    N.state.cover.covering hinj N.state.parent_surjective
  have hlast : T.stages (Fin.last T.length)=B.copy N.state.cover.parent := by
    change (source.stages (Fin.last source.length)).copy N.state.cover.parent=_
    rw [hfinal]
  have hcons := P.nativeCover_pathCycle_irreducible A source hinj hcycle hirr
    N.state.cover.parent N.system N.state.cover.covering
  exact ⟨T,hT,hlast,source.nativeCoverStrategy_profileRank N.state.cover.parent N.system
    N.state.cover.covering hinj N.state.parent_surjective (Fin.last source.length),hcons⟩

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

import ImpDichotomy.CSP.NativeParallelogramCoverings
import ImpDichotomy.CSP.NativeCoverStrategyRanks
import ImpDichotomy.CSP.ParallelogramMixedProjections
import ImpDichotomy.CSP.StrategyInitialIdentities

/-! # Literal copies and exact source-stage ranks of the initial histories -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

variable (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w)

theorem initial_mixed_originalPart (i : Fin (S.length+1)) :
    ((ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S).stages i).originalPart free=
      S.stages i := by
  apply ClosedDomains.eq_of_domains_eq
  rfl

theorem initial_mixed_replacementPart (i : Fin (S.length+1)) :
    ((ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S).stages i).replacementPart free=
      (ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV S).stages i := by
  apply ClosedDomains.eq_of_domains_eq
  funext z
  change (S.stages i).domains (mixedParent free (replacementEmbedding free z))=
    (S.stages i).domains (parent free z)
  rw [mixedParent_embedding]

theorem initial_mixed_base_pull (i : Fin (S.length+1)) (z : Variable free) :
    ((ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S).stages i).domains
      (replacementEmbedding free z)=
    ((ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S).stages i).domains
      (.inl (parent free z)) := by
  change (S.stages i).domains (mixedParent free (replacementEmbedding free z))=
    (S.stages i).domains (parent free z)
  rw [mixedParent_embedding]

theorem initial_mixed_profileRank (i : Fin (S.length+1)) :
    (ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S).profileRank i=
      S.profileRank i :=
  S.nativeCoverStrategy_profileRank (mixedParent free) (mixedSystem U V free corners)
    (mixed_covering U V free corners hinjU hinjV) (whole_scope_injective U V hinjU hinjV)
    (mixedParent_surjective free) i

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

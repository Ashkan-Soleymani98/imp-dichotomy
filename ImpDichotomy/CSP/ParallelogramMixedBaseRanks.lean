import ImpDichotomy.CSP.ParallelogramMixedProjectedHistory
import ImpDichotomy.CSP.StrategyBaseStageRanks

/-! # The replacement profile is bounded by any earlier mixed stage

This starts at the actual source-final base, while the complete older
source strategy remains available to justify the next-reduction theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem replacement_profileRank_le_mixed_stage
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hmin : ∀ k : Fin T.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
      (T.kinds k) ((T.stages k.castSucc).replacementPart free) ((T.stages k.succ).replacementPart free))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (i j : Fin (T.length+1)) (hij : i≤j) :
    DomainProfile.domainRank (replacement U V free corners).toScoped.vars
      ((T.stages j).replacementPart free).domains≤T.profileRank i := by
  have hle := T.comapped_profileRank_le_between (replacementEmbedding free) hmin hw hr i j hij
  exact hle.trans (DomainProfile.domainRank_reindex_le (mixedSystem U V free corners).toScoped.vars
    (replacement U V free corners).toScoped.vars (replacementEmbedding free) (T.stages i).domains
    (fun _ _ => Finset.mem_univ _))

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

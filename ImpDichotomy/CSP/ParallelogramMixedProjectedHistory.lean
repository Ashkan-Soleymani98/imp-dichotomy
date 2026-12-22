import ImpDichotomy.CSP.ParallelogramMixedProjections
import ImpDichotomy.CSP.MinimalReductionRankBounds
import ImpDichotomy.CSP.StutteringStrategies

/-! # Actual minimal replacement histories inside a mixed strategy

Minimality is required only after projecting to the replacement. The old
internal image domains may be nonminimal after linear steps. The literal
replacement history still compresses to a proper minimal strategy, and its
distinct-domain rank stays within the original parent-domain bound.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

noncomputable def replacementHistory
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hmin : ∀ i : Fin T.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
      (T.kinds i) ((T.stages i.castSucc).replacementPart free)
        ((T.stages i.succ).replacementPart free)) :
    StutteringStrategy (replacement U V free corners).toScoped w where
  length := T.length
  stages := fun i => (T.stages i).replacementPart free
  initial := by
    funext z
    have h := congrFun T.initial (replacementEmbedding free z)
    change (T.stages 0).domains (replacementEmbedding free z)=A (mixedParent free (replacementEmbedding free z)) at h
    change (T.stages 0).domains (replacementEmbedding free z)=A (parent free z)
    simpa only [mixedParent_embedding] using h
  kinds := T.kinds
  step := hmin
  oneConsistent := fun i =>
    (projected_scoped_oneConsistent U V free hV corners (T.stages i)
      (T.stage_subset_original i) (T.oneConsistent i)).2
  nonempty := fun i =>
    (ClosedDomains.projected_nonempty U V free corners (T.stages i) (T.nonempty i)).2
  nullary := (projected_scoped_nullaryFeasible U V free hV corners (T.stages 0)
    (T.oneConsistent 0) (T.nonempty 0) T.nullary).2

theorem exists_minimal_replacement_history
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hmin : ∀ i : Fin T.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
      (T.kinds i) ((T.stages i.castSucc).replacementPart free)
        ((T.stages i.succ).replacementPart free)) :
    ∃ S : ReductionStrategy (replacement U V free corners).toScoped w,S.IsMinimal ∧
      S.stages (Fin.last S.length)=(T.stages (Fin.last T.length)).replacementPart free ∧
        S.length≤T.length :=
  (replacementHistory U V free hV corners T hmin).exists_minimal_strategy rfl

theorem replacement_profileRank_le_parent
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hmin : ∀ i : Fin T.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
      (T.kinds i) ((T.stages i.castSucc).replacementPart free)
        ((T.stages i.succ).replacementPart free))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (k : Fin (T.length+1)) :
    DomainProfile.domainRank (replacement U V free corners).toScoped.vars
      ((T.stages k).replacementPart free).domains≤DomainProfile.domainRank Finset.univ A := by
  have hle := T.comapped_profileRank_le (replacementEmbedding free) hmin hw hr k
  have hinitial : ((T.stages 0).replacementPart free).domains=A ∘ parent free := by
    funext z
    have h := congrFun T.initial (replacementEmbedding free z)
    change (T.stages 0).domains (replacementEmbedding free z)=A (mixedParent free (replacementEmbedding free z)) at h
    change (T.stages 0).domains (replacementEmbedding free z)=A (parent free z)
    simpa only [mixedParent_embedding] using h
  change DomainProfile.domainRank (replacement U V free corners).toScoped.vars
      ((T.stages k).replacementPart free).domains≤
    DomainProfile.domainRank (replacement U V free corners).toScoped.vars
      ((T.stages 0).replacementPart free).domains at hle
  rw [hinitial] at hle
  exact hle.trans (DomainProfile.domainRank_reindex_le Finset.univ Finset.univ
    (parent free) A (fun _ _ => Finset.mem_univ _))

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

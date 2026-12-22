import ImpDichotomy.CSP.ParallelogramMixedInitialBodies
import ImpDichotomy.CSP.ParallelogramMixedInitialCopies
import ImpDichotomy.CSP.ParallelogramMixedBodyHistoryViews

/-!
# Actual initialization of the source-9.9 mixed history

The entire minimal source strategy is copied literally. The base is its
source-final index, so its profile is exactly the source-final profile.
Body feasibility is derived from its actual subdirect solution relation
and retained source nullaries, including the zero-variable case.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem initial_mixed_history_bundle
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (hS : S.IsMinimal)
    (hbody : (U.toScoped.withDomains (S.stages (Fin.last S.length)).domains).HasSubdirectSolutions)
    (hphi : ((replacement U V free corners).toScoped.withDomains
      ((ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV S).stages
        (Fin.last S.length)).domains).Solutions.Nonempty)
    (hunsat : ¬((whole U V).toScoped.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty) :
    let T := ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S
    T.IsMinimal ∧ MixedHistoryMetadata U V free corners S.length T ∧
      MixedBodyHistory U V free corners S.length T ∧
      T.profileRank (Fin.last S.length)=S.profileRank (Fin.last S.length) ∧
      ((T.stages (Fin.last S.length)).replacementPart free)=
        (ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV S).stages
          (Fin.last S.length) ∧
      ((replacement U V free corners).toScoped.withDomains
        ((T.stages (Fin.last S.length)).replacementPart free).domains).Solutions.Nonempty ∧
      (∀ z : Variable free,(T.stages (Fin.last S.length)).domains (replacementEmbedding free z)=
        (T.stages (Fin.last S.length)).domains (.inl (parent free z))) ∧
      ¬((whole U V).toScoped.withDomains
        ((T.stages (Fin.last S.length)).originalPart free).domains).Solutions.Nonempty := by
  let T := ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S
  have hT : T.IsMinimal :=
    ReductionStrategy.parallelogramMixedStrategy_minimal U V free corners hinjU hinjV S hS
  have hbodyEq := initial_mixed_originalPart U V free corners hinjU hinjV S (Fin.last S.length)
  have hbodySat : (U.toScoped.withDomains
      ((T.stages (Fin.last T.length)).originalPart free).domains).Solutions.Nonempty := by
    exact (congrArg (fun E : ClosedDomains (X := X) w =>
      (U.toScoped.withDomains E.domains).Solutions.Nonempty) hbodyEq).mpr
        (source_final_body_solution_of_subdirect U V S hbody)
  have hbodySD : (U.toScoped.withDomains
      ((T.stages (Fin.last T.length)).originalPart free).domains).HasSubdirectSolutions := by
    exact (congrArg (fun E : ClosedDomains (X := X) w =>
      (U.toScoped.withDomains E.domains).HasSubdirectSolutions) hbodyEq).mpr hbody
  have hmetadata : MixedHistoryMetadata U V free corners S.length T := {
    replacement_minimal := fun i => (ClosedDomains.projected_minimal_reductions U V free corners (hT i)).2
    controlled := Or.inl hT
    body_nonempty := hbodySat
    body_subdirect := hbodySD }
  have hhistory : MixedBodyHistory U V free corners S.length T :=
    MixedBodyHistory.at_last_base U V free corners T hbodySat hbodySD
  have hcopy := initial_mixed_replacementPart U V free corners hinjU hinjV S (Fin.last S.length)
  have hphiT : ((replacement U V free corners).toScoped.withDomains
      ((T.stages (Fin.last S.length)).replacementPart free).domains).Solutions.Nonempty := by
    rw [hcopy]
    exact hphi
  have hunsatT : ¬((whole U V).toScoped.withDomains
      ((T.stages (Fin.last S.length)).originalPart free).domains).Solutions.Nonempty := by
    rw [hbodyEq]
    exact hunsat
  exact ⟨hT,hmetadata,hhistory,initial_mixed_profileRank U V free corners hinjU hinjV S _,hcopy,hphiT,
    initial_mixed_base_pull U V free corners hinjU hinjV S _,hunsatT⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

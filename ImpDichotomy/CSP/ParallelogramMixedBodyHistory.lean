import ImpDichotomy.CSP.ParallelogramMixedHistoryMetadata
import ImpDichotomy.CSP.MixedHistoryLinearCompletion

/-!
# Actual body feasibility and linear image equations throughout the mixed history

The fixed base is the source's final stage. Every subsequent body stage
retains an actual solution and a subdirect solution relation. Each linear
step records its literal restricted-coordinate image in the original
native solution relation. Earlier minimal source stages remain present
but need not satisfy these post-base equations.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

def HasBodyLinearImage (U : System X (fun x => (A x : Set D)) m) (free : Finset X)
    (E F : ClosedDomains (X := MixedVariable free) w) : Prop :=
  ∀ x∉free, {a : (A x : Set D) | a.val∈F.domains (.inl x)}=
    restrictedCoordinateImage U.Solutions
      (fun q => {a : (A q : Set D) |
        a.val∈if q∈free then F.domains (.inl q) else E.domains (.inl q)}) x

structure MixedBodyHistory
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w) : Prop where
  feasible : ∀ i : Fin (S.length+1),base ≤ i.val →
    (U.toScoped.withDomains ((S.stages i).originalPart free).domains).Solutions.Nonempty
  subdirect : ∀ i : Fin (S.length+1),base ≤ i.val →
    (U.toScoped.withDomains ((S.stages i).originalPart free).domains).HasSubdirectSolutions
  linear_images : ∀ j : Fin S.length,base≤j.val → S.kinds j=.linear →
    HasBodyLinearImage U free (S.stages j.castSucc) (S.stages j.succ)

theorem MixedBodyHistory.extend
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : MixedBodyHistory U V free corners base S)
    (kind : ReductionKind) (F : ClosedDomains (X := MixedVariable free) w)
    (hstep : HasReductionType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F)
    (hproper : IsProperReduction (mixedSystem U V free corners).toScoped
      (S.stages (Fin.last S.length)) F)
    (hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hsat : (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty)
    (hsub : (U.toScoped.withDomains (F.originalPart free).domains).HasSubdirectSolutions)
    (himage : kind=.linear → HasBodyLinearImage U free (S.stages (Fin.last S.length)) F) :
    MixedBodyHistory U V free corners base (S.extend kind F hstep hproper hone hne) where
  feasible := by
    intro i hi
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · intro _
      exact (congrArg (fun E : ClosedDomains (X := MixedVariable free) w =>
        (U.toScoped.withDomains (E.originalPart free).domains).Solutions.Nonempty)
        (S.extend_last_stage kind F hstep hproper hone hne)).mpr hsat
    · intro hj
      exact (congrArg (fun E : ClosedDomains (X := MixedVariable free) w =>
        (U.toScoped.withDomains (E.originalPart free).domains).Solutions.Nonempty)
        (S.extend_stage_castSucc kind F hstep hproper hone hne j)).mpr (hS.feasible j hj)
  subdirect := by
    intro i hi
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · intro _
      exact (congrArg (fun E : ClosedDomains (X := MixedVariable free) w =>
        (U.toScoped.withDomains (E.originalPart free).domains).HasSubdirectSolutions)
        (S.extend_last_stage kind F hstep hproper hone hne)).mpr hsub
    · intro hj
      exact (congrArg (fun E : ClosedDomains (X := MixedVariable free) w =>
        (U.toScoped.withDomains (E.originalPart free).domains).HasSubdirectSolutions)
        (S.extend_stage_castSucc kind F hstep hproper hone hne j)).mpr (hS.subdirect j hj)
  linear_images := by
    intro j hj hkind
    refine Fin.lastCases ?_ (fun q => ?_) j hj hkind
    · intro _ hk
      have hk' : kind=.linear := by simpa only [ReductionStrategy.extend,Fin.lastCases_last] using hk
      simpa only [ReductionStrategy.extend,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.succ_last]
        using himage hk'
    · intro hq hk
      have hk' : S.kinds q=.linear := by simpa only [ReductionStrategy.extend,Fin.lastCases_castSucc] using hk
      simpa only [ReductionStrategy.extend,Fin.lastCases_castSucc,Fin.succ_castSucc]
        using hS.linear_images q hq hk'

theorem MixedBodyHistory.extend_minimal_nonlinear
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : MixedBodyHistory U V free corners base S) (hbase : base≤S.length)
    (kind : ReductionKind) (hk : kind≠.linear) (F : ClosedDomains (X := MixedVariable free) w)
    (hstep : HasReductionType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F)
    (hproper : IsProperReduction (mixedSystem U V free corners).toScoped
      (S.stages (Fin.last S.length)) F)
    (hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hmin : IsMinimalReductionOfType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈U.toScoped.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsat : (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty) :
    MixedBodyHistory U V free corners base (S.extend kind F hstep hproper hone hne) :=
  hS.extend U V free corners base S kind F hstep hproper hone hne hsat
    (mixed_minimal_body_subdirect U V free corners hmin hw hr htables
      (hS.subdirect (Fin.last S.length) hbase) hsat)
    (fun h => (hk h).elim)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

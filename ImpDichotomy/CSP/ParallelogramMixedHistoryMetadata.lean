import ImpDichotomy.CSP.ParallelogramMixedHistoryExtensions
import ImpDichotomy.CSP.StrategyExtensionProfiles

/-! # The maintained literal surrounding history in source 9.9

Replacement minimality is separated from surrounding minimality. Actual
body feasibility and subdirectness are retained as semantic conclusions,
while the saved ancestor supplies the rank comparison after a nonminimal
linear image completion.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

structure MixedHistoryMetadata
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w) : Prop where
  replacement_minimal : ReplacementStepsMinimal U V free corners S
  controlled : S.HasControlledLinearHistoryAfter base
  body_nonempty : (U.toScoped.withDomains
    ((S.stages (Fin.last S.length)).originalPart free).domains).Solutions.Nonempty
  body_subdirect : (U.toScoped.withDomains
    ((S.stages (Fin.last S.length)).originalPart free).domains).HasSubdirectSolutions

theorem MixedHistoryMetadata.extend_minimal
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : MixedHistoryMetadata U V free corners base S)
    (kind : ReductionKind) (F : ClosedDomains (X := MixedVariable free) w)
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
    MixedHistoryMetadata U V free corners base (S.extend kind F hstep hproper hone hne) where
  replacement_minimal := hS.replacement_minimal.extend_of_mixed_minimal U V free corners S
    kind F hstep hproper hone hne hmin
  controlled := hS.controlled.extend_minimal kind F hstep hproper hone hne hmin
  body_nonempty := by
    exact (congrArg (fun E : ClosedDomains (X := MixedVariable free) w =>
      (U.toScoped.withDomains (E.originalPart free).domains).Solutions.Nonempty)
      (S.extend_last_stage kind F hstep hproper hone hne)).mpr hsat
  body_subdirect := by
    simpa [ReductionStrategy.extend] using
      mixed_minimal_body_subdirect U V free corners hmin hw hr htables hS.body_subdirect hsat

/-- The body conclusions here are actual outputs of the linear completion.
The new surrounding step itself is not required to be minimal. -/
theorem MixedHistoryMetadata.extend_linear
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : MixedHistoryMetadata U V free corners base S)
    (F : ClosedDomains (X := MixedVariable free) w)
    (hstep : HasReductionType (mixedSystem U V free corners).toScoped .linear
      (S.stages (Fin.last S.length)) F)
    (hproper : IsProperReduction (mixedSystem U V free corners).toScoped
      (S.stages (Fin.last S.length)) F)
    (hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hbase : base≤S.length)
    (hmin : IsMinimalReductionOfType (replacement U V free corners).toScoped .linear
      ((S.stages (Fin.last S.length)).replacementPart free) (F.replacementPart free))
    (hkernels : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((S.stages (Fin.last S.length)).domains y).card →
        linearKernel ((S.stages (Fin.last S.length)).operation y)≠⊤)
    (htriv : ∃ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((S.stages (Fin.last S.length)).domains y).card)
    (hsat : (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty)
    (hsub : (U.toScoped.withDomains (F.originalPart free).domains).HasSubdirectSolutions) :
    MixedHistoryMetadata U V free corners base (S.extend .linear F hstep hproper hone hne) where
  replacement_minimal := hS.replacement_minimal.extend U V free corners S
    .linear F hstep hproper hone hne hmin
  controlled := hS.controlled.extend_linear hbase F hstep hproper hone hne hkernels htriv
  body_nonempty := by
    exact (congrArg (fun E : ClosedDomains (X := MixedVariable free) w =>
      (U.toScoped.withDomains (E.originalPart free).domains).Solutions.Nonempty)
      (S.extend_last_stage .linear F hstep hproper hone hne)).mpr hsat
  body_subdirect := by simpa [ReductionStrategy.extend] using hsub

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

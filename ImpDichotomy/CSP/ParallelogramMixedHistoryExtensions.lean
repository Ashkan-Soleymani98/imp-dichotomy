import ImpDichotomy.CSP.ParallelogramMixedProjectedHistory
import ImpDichotomy.CSP.StrategySavedLinearAncestors
import ImpDichotomy.CSP.ScopedMinimalSubdirectSolutions

/-!
# Literal mixed history metadata after an actual extension

Only replacement steps need be minimal during a nonminimal linear
surrounding step. Ordinary minimal surrounding steps also preserve the
body's actual subdirect solution relation after actual body feasibility
has been proved. No solution-preservation principle is introduced here.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

/-- This certificate concerns literal projected steps, including stutters. -/
def ReplacementStepsMinimal
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w) : Prop :=
  ∀ i : Fin S.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
    (S.kinds i) ((S.stages i.castSucc).replacementPart free)
      ((S.stages i.succ).replacementPart free)

theorem ReplacementStepsMinimal.extend
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : ReplacementStepsMinimal U V free corners S)
    (kind : ReductionKind) (F : ClosedDomains (X := MixedVariable free) w)
    (hstep : HasReductionType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F)
    (hproper : IsProperReduction (mixedSystem U V free corners).toScoped
      (S.stages (Fin.last S.length)) F)
    (hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hmin : IsMinimalReductionOfType (replacement U V free corners).toScoped kind
      ((S.stages (Fin.last S.length)).replacementPart free) (F.replacementPart free)) :
    ReplacementStepsMinimal U V free corners (S.extend kind F hstep hproper hone hne) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [ReductionStrategy.extend,Fin.lastCases_last,Fin.lastCases_castSucc,
      Fin.succ_last] using hmin
  · simpa only [ReductionStrategy.extend,Fin.lastCases_castSucc,Fin.succ_castSucc] using hS j

theorem ReplacementStepsMinimal.extend_of_mixed_minimal
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : ReplacementStepsMinimal U V free corners S)
    (kind : ReductionKind) (F : ClosedDomains (X := MixedVariable free) w)
    (hstep : HasReductionType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F)
    (hproper : IsProperReduction (mixedSystem U V free corners).toScoped
      (S.stages (Fin.last S.length)) F)
    (hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hmin : IsMinimalReductionOfType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F) :
    ReplacementStepsMinimal U V free corners (S.extend kind F hstep hproper hone hne) :=
  hS.extend U V free corners S kind F hstep hproper hone hne
    (ClosedDomains.projected_minimal_reductions U V free corners hmin).2

theorem mixed_minimal_body_subdirect
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    {E F : ClosedDomains (X := MixedVariable free) w} {kind : ReductionKind}
    (hmin : IsMinimalReductionOfType (mixedSystem U V free corners).toScoped kind E F)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈U.toScoped.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : (U.toScoped.withDomains (E.originalPart free).domains).HasSubdirectSolutions)
    (hsat : (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty) :
    (U.toScoped.withDomains (F.originalPart free).domains).HasSubdirectSolutions :=
  (ClosedDomains.projected_minimal_reductions U V free corners hmin).1.subdirectSolutions
    hw hr htables hsub hsat

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

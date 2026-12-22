import ImpDichotomy.CSP.ParallelogramMixedStates
import ImpDichotomy.CSP.ParallelogramMixedNonlinearExtension

/-! # Actual maintained states after certified mixed-history extensions -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem MixedHistoryState.extend
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base bound : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (state : MixedHistoryState U V free corners base bound S)
    (kind : ReductionKind) (F : ClosedDomains (X := MixedVariable free) w)
    (hstep : HasReductionType (mixedSystem U V free corners).toScoped kind
      (S.stages (Fin.last S.length)) F)
    (hproper : IsProperReduction (mixedSystem U V free corners).toScoped
      (S.stages (Fin.last S.length)) F)
    (hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hmetadata : MixedHistoryMetadata U V free corners base (S.extend kind F hstep hproper hone hne))
    (hhistory : MixedBodyHistory U V free corners base (S.extend kind F hstep hproper hone hne))
    (hphi : ((replacement U V free corners).toScoped.withDomains (F.replacementPart free).domains).Solutions.Nonempty) :
    MixedHistoryState U V free corners base bound (S.extend kind F hstep hproper hone hne) := by
  have hb : base≤(S.extend kind F hstep hproper hone hne).length :=
    state.base_le.trans (Nat.le_succ _)
  have hstage : (S.extend kind F hstep hproper hone hne).stages ⟨base,Nat.lt_succ_of_le hb⟩=
      S.stages ⟨base,Nat.lt_succ_of_le state.base_le⟩ :=
    S.extend_stage_castSucc kind F hstep hproper hone hne ⟨base,Nat.lt_succ_of_le state.base_le⟩
  refine ⟨hb,hmetadata,hhistory,?_,?_,?_,?_⟩
  · rw [S.extend_profileRank_at_base kind F hstep hproper hone hne base state.base_le]
    exact state.base_bound
  · intro z
    rw [hstage]
    exact state.base_pull z
  · change ((replacement U V free corners).toScoped.withDomains
      (((S.extend kind F hstep hproper hone hne).stages (Fin.last (S.length+1))).replacementPart free).domains).Solutions.Nonempty
    rw [S.extend_last_stage]
    exact hphi
  · rw [hstage]
    exact state.whole_unsat

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l N bound : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem MixedHistoryState.extend_prioritized_nonlinear
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (state : MixedHistoryState U V free corners base bound S)
    (step : ReductionStrategy.NativePrioritizedNonlinearStep S)
    (e : Variable free≃Fin N)
    (hinj : ∀ j,Function.Injective ((replacement U V free corners).constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : ((replacement U V free corners).renameVariables e).toScoped.IsCycleConsistent)
    (hirr : ((replacement U V free corners).renameVariables e).toScoped.IsIrreducible)
    (h97 : SmallerNonlinearIH w (bound+1)) :
    MixedHistoryState U V free corners base bound
      (S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty) := by
  let b : Fin (S.length+1) := ⟨base,Nat.lt_succ_of_le state.base_le⟩
  obtain ⟨hmeta,hphi,_⟩ := MixedHistoryMetadata.extend_prioritized_nonlinear U V hA hU hVclosed
    free hV corners S b state.metadata step e hinj hw hr hcycle hirr state.replacement_sat state.base_bound h97
  have hbody : (U.toScoped.withDomains (step.target.originalPart free).domains).Solutions.Nonempty := by
    have h := hmeta.body_nonempty
    change (U.toScoped.withDomains
      (((S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty).stages
        (Fin.last (S.length+1))).originalPart free).domains).Solutions.Nonempty at h
    rw [S.extend_last_stage] at h
    exact h
  have hphiF : ((replacement U V free corners).toScoped.withDomains
      (step.target.replacementPart free).domains).Solutions.Nonempty := by
    change ((replacement U V free corners).toScoped.withDomains
      (((S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty).stages
        (Fin.last (S.length+1))).replacementPart free).domains).Solutions.Nonempty at hphi
    rw [S.extend_last_stage] at hphi
    exact hphi
  have hhistory := MixedBodyHistory.extend_minimal_nonlinear U V free corners base S state.body_history
    state.base_le step.kind step.nonlinear step.target step.minimal.1 step.proper step.oneConsistent
    step.nonempty step.minimal hw hr (U.toScoped_constraints_closed hA hU) hbody
  exact state.extend U V free corners base bound S step.kind step.target step.minimal.1 step.proper
    step.oneConsistent step.nonempty hmeta hhistory hphiF

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

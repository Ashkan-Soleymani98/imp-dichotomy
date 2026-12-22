import ImpDichotomy.CSP.ParallelogramMixedStateExtensions
import ImpDichotomy.CSP.ParallelogramMixedLinearCandidate

/-! # An actual longer maintained state in the linear case -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l bound : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem MixedHistoryState.exists_linear_extension
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (state : MixedHistoryState U V free corners base bound S)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hno : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
        NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (hkernels : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((S.stages (Fin.last S.length)).domains y).card →
        linearKernel ((S.stages (Fin.last S.length)).operation y)≠⊤) :
    ∃ T : ReductionStrategy (mixedSystem U V free corners).toScoped w,
      MixedHistoryState U V free corners base bound T ∧ T.length=S.length+1 := by
  let b : Fin (S.length+1) := ⟨base,Nat.lt_succ_of_le state.base_le⟩
  have htriv := state.exists_nontrivial_free U V free hV corners base bound S
  obtain ⟨F,hstep,hproper,hone,hne,hminR,hphi,hbody,hsub,himage⟩ :=
    exists_mixed_linear_candidate U V hA hU hVclosed free hV corners S b state.body_history state.base_pull
      hw hr hno hkernels htriv state.replacement_sat
  have htrivAll : ∃ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((S.stages (Fin.last S.length)).domains y).card := by
    obtain ⟨x,hx⟩ := htriv
    exact ⟨.inl x.val,Finset.mem_univ _,hx⟩
  have hmetadata := MixedHistoryMetadata.extend_linear U V free corners base S state.metadata F
    hstep hproper hone hne state.base_le hminR hkernels htrivAll hbody hsub
  have hhistory := MixedBodyHistory.extend U V free corners base S state.body_history .linear F
    hstep hproper hone hne hbody hsub (fun _ => himage)
  exact ⟨S.extend .linear F hstep hproper hone hne,
    state.extend U V free corners base bound S .linear F hstep hproper hone hne hmetadata hhistory hphi,rfl⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

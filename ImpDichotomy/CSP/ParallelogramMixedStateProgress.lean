import ImpDichotomy.CSP.ParallelogramMixedLinearState
import ImpDichotomy.CSP.NativePrioritizedReductions
import ImpDichotomy.CSP.NativeParallelogramInitialConsistency

/-! # Every actual maintained mixed state has a proper extension

Global case priority selects an actual nonlinear candidate or supplies
all proper nontrivial linear kernels. Both branches construct a literal
longer state. No extension or solution-preservation oracle is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l nMixed nReplace bound : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem MixedHistoryState.exists_extension
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (eMixed : MixedVariable free≃Fin nMixed) (eReplace : Variable free≃Fin nReplace)
    (hcycleMixed : ((mixedSystem U V free corners).renameVariables eMixed).toScoped.IsCycleConsistent)
    (hcycleReplace : ((replacement U V free corners).renameVariables eReplace).toScoped.IsCycleConsistent)
    (hirrReplace : ((replacement U V free corners).renameVariables eReplace).toScoped.IsIrreducible)
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (state : MixedHistoryState U V free corners base bound S)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (h97 : SmallerNonlinearIH w (bound+1)) :
    ∃ T : ReductionStrategy (mixedSystem U V free corners).toScoped w,
      MixedHistoryState U V free corners base bound T ∧ T.length=S.length+1 := by
  have hMixed := mixed_compatible U V free corners (fun x => restrictedOperation (hA x)) hU hVclosed
  rcases S.exists_native_prioritized_nonlinear_or_all_linear_kernels eMixed
      (mixed_scope_injective U V free corners hinjU hinjV) (fun y => hA (mixedParent free y)) hMixed
      hw hr hcycleMixed with hStep | hLinear
  · obtain ⟨step⟩ := hStep
    exact ⟨S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty,
      state.extend_prioritized_nonlinear U V hA hU hVclosed free hV corners base S step eReplace
        (replacement_scope_injective U V free corners hinjU hinjV) hw hr hcycleReplace hirrReplace h97,rfl⟩
  · obtain ⟨hno,hkernels⟩ := hLinear
    exact state.exists_linear_extension U V hA hU hVclosed free hV corners base S hw hr hno hkernels

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

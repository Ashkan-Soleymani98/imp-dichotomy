import ImpDichotomy.CSP.ParallelogramMixedNonlinearBody
import ImpDichotomy.CSP.ParallelogramMixedReplacementCalls

/-! # The actual nonlinear mixed-history extension

Every actual prioritized candidate gives a literal longer surrounding
strategy, retains its saved ancestor and body subdirectness, preserves
replacement satisfiability, and keeps the source-final base rank exactly.
The linear case and its full historical image invariant remain separate.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l N bound : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem MixedHistoryMetadata.extend_prioritized_nonlinear
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1)) (hS : MixedHistoryMetadata U V free corners base.val S)
    (step : ReductionStrategy.NativePrioritizedNonlinearStep S)
    (e : Variable free≃Fin N)
    (hinj : ∀ j,Function.Injective ((replacement U V free corners).constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : ((replacement U V free corners).renameVariables e).toScoped.IsCycleConsistent)
    (hirr : ((replacement U V free corners).renameVariables e).toScoped.IsIrreducible)
    (hsat : ((replacement U V free corners).toScoped.withDomains
      ((S.stages (Fin.last S.length)).replacementPart free).domains).Solutions.Nonempty)
    (hbound : S.profileRank base≤bound) (h97 : SmallerNonlinearIH w (bound+1)) :
    let T := S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty
    MixedHistoryMetadata U V free corners base.val T ∧
      ((replacement U V free corners).toScoped.withDomains
        ((T.stages (Fin.last T.length)).replacementPart free).domains).Solutions.Nonempty ∧
      T.profileRank base.castSucc=S.profileRank base := by
  let T := S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty
  have htables := U.toScoped_constraints_closed hA hU
  have hbody := hS.prioritized_nonlinear_body_solution U V free hV corners S base step
    hw hr htables hbound h97
  have hreplace := mixed_nonlinear_replacement_preserves U V hA hU hVclosed free hV corners S
    hS.replacement_minimal step.target step.kind step.nonlinear step.minimal.1 e hinj hw hr
    hcycle hirr hsat step.oneConsistent step.nonempty base hbound h97
  refine ⟨MixedHistoryMetadata.extend_minimal U V free corners base.val S hS step.kind step.target
    step.minimal.1 step.proper step.oneConsistent step.nonempty step.minimal hw hr htables hbody,?_,?_⟩
  · change ((replacement U V free corners).toScoped.withDomains
      (((S.extend step.kind step.target step.minimal.1 step.proper step.oneConsistent step.nonempty).stages
        (Fin.last (S.length+1))).replacementPart free).domains).Solutions.Nonempty
    rw [S.extend_last_stage]
    exact hreplace
  · exact S.extend_profileRank_castSucc step.kind step.target step.minimal.1 step.proper
      step.oneConsistent step.nonempty base

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

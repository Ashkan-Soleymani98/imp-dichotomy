import ImpDichotomy.CSP.ParallelogramMixedHistoryMetadata
import ImpDichotomy.CSP.NativePrioritizedReductions
import ImpDichotomy.CSP.ParallelogramMixedInitialCalls
import ImpDichotomy.CSP.ScopedSubdirectAbsorbingPreservation

/-! # Every actual prioritized nonlinear candidate preserves the body

Before the first linear image step, the actual minimal history justifies
the earlier/current-rank call. Afterwards the recorded ancestor supplies
strict smaller-rank central/PC calls. Absorption uses the actual finite
binary-term fold. No body-rank or body-preservation oracle is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l bound : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem MixedHistoryMetadata.prioritized_nonlinear_body_solution
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1)) (hS : MixedHistoryMetadata U V free corners base.val S)
    (step : ReductionStrategy.NativePrioritizedNonlinearStep S)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈U.toScoped.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hbound : S.profileRank base≤bound) (h97 : SmallerNonlinearIH w (bound+1)) :
    (U.toScoped.withDomains (step.target.originalPart free).domains).Solutions.Nonempty := by
  have hsmall : SmallerNonlinearIH w bound := by
    intro N P B C kind hrank
    exact h97 P B C kind (hrank.trans_le (Nat.le_succ _))
  rcases hS.controlled with hmin | ⟨ancestor,hbase⟩
  · exact mixed_nonlinear_body_preserves_of_minimal_history U V free hV corners S hmin
      step.target step.kind step.nonlinear step.minimal.1 hw hr htables
      hS.body_subdirect hS.body_nonempty step.oneConsistent step.nonempty base hbound h97
  · cases hk : step.kind with
    | absorbing =>
        have htype : HasReductionType (mixedSystem U V free corners).toScoped .absorbing
            (S.stages (Fin.last S.length)) step.target := by simpa only [hk] using step.minimal.1
        have hbody := (ClosedDomains.projected_reduction_types U V free corners htype).1
        exact hbody.absorbing_preserves_subdirect_solutions htables
          hS.body_subdirect hS.body_nonempty
          (ClosedDomains.projected_nonempty U V free corners step.target step.nonempty).1
    | central =>
        have htype : HasReductionType (mixedSystem U V free corners).toScoped .central
            (S.stages (Fin.last S.length)) step.target := by simpa only [hk] using step.minimal.1
        exact mixed_central_body_preserves_of_saved_ancestor U V free hV corners S step.target htype
          hw hr htables hS.body_subdirect hS.body_nonempty step.oneConsistent step.nonempty
          (step.central_noBinary hk) ancestor.stage ancestor.minimal_prefix ancestor.proper_kernels
          ancestor.nontrivial base hbase hbound hsmall
    | pc =>
        have htype : HasReductionType (mixedSystem U V free corners).toScoped .pc
            (S.stages (Fin.last S.length)) step.target := by simpa only [hk] using step.minimal.1
        exact mixed_pc_body_preserves_of_saved_ancestor U V free hV corners S step.target htype
          hw hr htables hS.body_subdirect hS.body_nonempty step.oneConsistent step.nonempty
          ancestor.stage ancestor.minimal_prefix ancestor.proper_kernels ancestor.nontrivial
          base hbase hbound hsmall
    | linear => exact False.elim (step.nonlinear hk)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

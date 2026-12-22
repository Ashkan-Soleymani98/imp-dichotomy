import ImpDichotomy.CSP.ParallelogramMixedProjectedHistory
import ImpDichotomy.CSP.NativeNonlinearPreservation
import ImpDichotomy.CSP.SatisfiableStrategyConsistency
import ImpDichotomy.CSP.ParallelogramMixedBaseRanks

/-! # The actual replacement-instance nonlinear induction call

The current replacement has a genuine compressed minimal history. Its
actual current solution gives all prefix solutions, so the proved 8.6
theorem derives current consistency after numbering. The displayed
source-final mixed profile bounds the exact 9.7 call, even after nonminimal
mixed linear steps. The earlier source prefix is retained.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l N bound : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem numbered_replacement_current_consistency
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hmin : ∀ i : Fin T.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
      (T.kinds i) ((T.stages i.castSucc).replacementPart free) ((T.stages i.succ).replacementPart free))
    (e : Variable free≃Fin N)
    (hinj : ∀ j,Function.Injective ((replacement U V free corners).constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈((replacement U V free corners).renameVariables e).toScoped.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : ((replacement U V free corners).renameVariables e).toScoped.IsCycleConsistent)
    (hirr : ((replacement U V free corners).renameVariables e).toScoped.IsIrreducible)
    (hsat : ((replacement U V free corners).toScoped.withDomains
      ((T.stages (Fin.last T.length)).replacementPart free).domains).Solutions.Nonempty) :
    (((replacement U V free corners).renameVariables e).toScoped.withDomains
      (((T.stages (Fin.last T.length)).replacementPart free).domains ∘ e.symm)).IsCycleConsistent ∧
    (((replacement U V free corners).renameVariables e).toScoped.withDomains
      (((T.stages (Fin.last T.length)).replacementPart free).domains ∘ e.symm)).IsIrreducible := by
  obtain ⟨S,hS,hfinal,_⟩ := exists_minimal_replacement_history U V free hV corners T hmin
  let R := S.nativeRenameStrategy e hinj
  have hsatS : ((replacement U V free corners).toScoped.withDomains
      (S.stages (Fin.last S.length)).domains).Solutions.Nonempty := by
    rw [hfinal]
    exact hsat
  have hsatR : (((replacement U V free corners).renameVariables e).toScoped.withDomains
      (R.stages (Fin.last R.length)).domains).Solutions.Nonempty :=
    (S.nativeRenameStrategy_solutions_nonempty_iff e hinj (Fin.last S.length)).mpr hsatS
  have hcons := R.consistency_at_stage_of_final_solution
    (S.nativeRenameStrategy_minimal hS e hinj) hw hr htables hcycle hirr hsatR (Fin.last R.length)
  change (((replacement U V free corners).renameVariables e).toScoped.withDomains
      ((S.stages (Fin.last S.length)).domains ∘ e.symm)).IsCycleConsistent ∧
    (((replacement U V free corners).renameVariables e).toScoped.withDomains
      ((S.stages (Fin.last S.length)).domains ∘ e.symm)).IsIrreducible at hcons
  rw [hfinal] at hcons
  exact hcons

theorem mixed_nonlinear_replacement_preserves
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hmin : ∀ i : Fin T.length,IsMinimalReductionOfType (replacement U V free corners).toScoped
      (T.kinds i) ((T.stages i.castSucc).replacementPart free) ((T.stages i.succ).replacementPart free))
    (F : ClosedDomains (X := MixedVariable free) w) (kind : ReductionKind) (hkind : kind≠.linear)
    (hF : HasReductionType (mixedSystem U V free corners).toScoped kind
      (T.stages (Fin.last T.length)) F)
    (e : Variable free≃Fin N)
    (hinj : ∀ j,Function.Injective ((replacement U V free corners).constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : ((replacement U V free corners).renameVariables e).toScoped.IsCycleConsistent)
    (hirr : ((replacement U V free corners).renameVariables e).toScoped.IsIrreducible)
    (hsat : ((replacement U V free corners).toScoped.withDomains
      ((T.stages (Fin.last T.length)).replacementPart free).domains).Solutions.Nonempty)
    (honeF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hneF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (base : Fin (T.length+1)) (hbound : T.profileRank base≤bound)
    (h97 : SmallerNonlinearIH w (bound+1)) :
    ((replacement U V free corners).toScoped.withDomains (F.replacementPart free).domains).Solutions.Nonempty := by
  have hcompat := compatible U V free corners (fun x => restrictedOperation (hA x)) hU hVclosed
  have htables := ((replacement U V free corners).renameVariables e).toScoped_constraints_closed
    (fun z => hA (parent free (e.symm z)))
    ((replacement U V free corners).renameVariables_preserved e hcompat)
  have hcons := numbered_replacement_current_consistency U V free hV corners T hmin e hinj
    hw hr htables hcycle hirr hsat
  have hFsub : ∀ y,F.domains y⊆A (mixedParent free y) := fun y =>
    (hF.1 y).trans (T.stage_subset_original (Fin.last T.length) y)
  have hone := (projected_scoped_oneConsistent U V free hV corners F hFsub honeF).2
  have hne := (ClosedDomains.projected_nonempty U V free corners F hneF).2
  have hEA : ∀ z,((T.stages (Fin.last T.length)).replacementPart free).domains z⊆A (parent free z) := by
    intro z
    have h := T.stage_subset_original (Fin.last T.length) (replacementEmbedding free z)
    change (T.stages (Fin.last T.length)).domains (replacementEmbedding free z)⊆
      A (mixedParent free (replacementEmbedding free z)) at h
    simpa only [mixedParent_embedding] using h
  exact (replacement U V free corners).nonlinear_preserves_after_renaming
    (fun z => hA (parent free z)) hcompat e hinj
    ((T.stages (Fin.last T.length)).replacementPart free) (F.replacementPart free) kind hkind
    (ClosedDomains.projected_reduction_types U V free corners hF).2 hEA hcons.1 hcons.2 hsat hone hne
    (Nat.lt_succ_of_le ((replacement_profileRank_le_mixed_stage U V free corners T hmin hw hr
      base (Fin.last T.length) (Fin.le_last _)).trans hbound)) h97

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

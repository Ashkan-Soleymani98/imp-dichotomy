import ImpDichotomy.CSP.ParallelogramMixedAncestorCalls

/-! # The actual nonlinear body call before the mixed linear phase

An ordinary minimal surrounding history bounds its current body profile
by the displayed source-final base. The earlier/current-rank 9.7 hypothesis
therefore applies before a nonminimal internal linear completion occurs.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l bound : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem mixed_nonlinear_body_preserves_of_minimal_history
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w) (hmin : T.IsMinimal)
    (F : ClosedDomains (X := MixedVariable free) w)
    (kind : ReductionKind) (hkind : kind≠.linear)
    (hF : HasReductionType (mixedSystem U V free corners).toScoped kind
      (T.stages (Fin.last T.length)) F)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈U.toScoped.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains).HasSubdirectSolutions)
    (hsat : (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains).Solutions.Nonempty)
    (honeF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hneF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (base : Fin (T.length+1)) (hbound : T.profileRank base≤bound)
    (h97 : SmallerNonlinearIH w (bound+1)) :
    (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty := by
  have hbody := (ClosedDomains.projected_reduction_types U V free corners hF).1
  have hFsub : ∀ y,F.domains y⊆A (mixedParent free y) := fun y =>
    (hF.1 y).trans (T.stage_subset_original (Fin.last T.length) y)
  have hone := (projected_scoped_oneConsistent U V free hV corners F hFsub honeF).1
  have hne := (ClosedDomains.projected_nonempty U V free corners F hneF).1
  have hwhole : T.profileRank (Fin.last T.length)≤T.profileRank base :=
    T.profileRank_le_at_of_minimal_prefix hw hr base (Fin.last T.length) (Fin.le_last _)
      (fun i _ => hmin i)
  have hbodyrank : DomainProfile.domainRank U.toScoped.vars
      ((T.stages (Fin.last T.length)).originalPart free).domains≤T.profileRank (Fin.last T.length) :=
    DomainProfile.domainRank_reindex_le (mixedSystem U V free corners).toScoped.vars U.toScoped.vars
      Sum.inl (T.stages (Fin.last T.length)).domains (fun _ _ => Finset.mem_univ _)
  exact h97 (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains)
    ((T.stages (Fin.last T.length)).originalPart free) (F.originalPart free) kind
    (Nat.lt_succ_of_le ((hbodyrank.trans hwhole).trans hbound)) hkind hbody rfl htables
    hsub.cycleConsistent hsub.irreducible hne hone hsat

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

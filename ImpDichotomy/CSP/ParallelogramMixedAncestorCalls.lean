import ImpDichotomy.CSP.ParallelogramMixedProjectedHistory
import ImpDichotomy.CSP.StrategyFirstLinearAncestors
import ImpDichotomy.CSP.LinearNonlinearCentralAncestor
import ImpDichotomy.CSP.PCAncestorPreservation
import ImpDichotomy.CSP.ScopedSubdirectSolutions
import ImpDichotomy.CSP.StrategyBaseStageRanks

/-! # Actual central and PC body calls in the mixed three-copy history

The saved ancestor is an actual displayed mixed stage with a minimal
prefix. Its profile bound is derived from a displayed source-final base.
Candidate support and nonemptiness come from literal mixed projections.
The body may have nonminimal internal image domains at the current stage.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem mixed_initial_profileRank_eq_parent
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w) :
    T.profileRank 0=DomainProfile.domainRank Finset.univ A := by
  change DomainProfile.domainRank Finset.univ (T.stages 0).domains=_
  rw [T.initial]
  exact DomainProfile.domainRank_reindex_eq Finset.univ Finset.univ (mixedParent free) A
    (fun _ _ => Finset.mem_univ _) (fun x _ => ⟨.inl x,Finset.mem_univ _,rfl⟩)

theorem mixed_minimal_prefix_rank_le_parent
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (k : Fin (T.length+1))
    (hprefix : ∀ i : Fin T.length,i.succ≤k → IsMinimalReductionOfType
      (mixedSystem U V free corners).toScoped (T.kinds i) (T.stages i.castSucc) (T.stages i.succ)) :
    T.profileRank k≤DomainProfile.domainRank Finset.univ A := by
  rw [← mixed_initial_profileRank_eq_parent U V free corners T]
  exact T.profileRank_le_of_minimal_prefix hw hr k hprefix

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l bound : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem mixed_central_body_preserves_of_saved_ancestor
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (F : ClosedDomains (X := MixedVariable free) w)
    (hF : HasReductionType (mixedSystem U V free corners).toScoped .central
      (T.stages (Fin.last T.length)) F)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈U.toScoped.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains).HasSubdirectSolutions)
    (hsat : (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains).Solutions.Nonempty)
    (honeF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hneF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (hno : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      NoProperBinaryAbsorber ((T.stages (Fin.last T.length)).operation y))
    (k : Fin (T.length+1))
    (hprefix : ∀ i : Fin T.length,i.succ≤k → IsMinimalReductionOfType
      (mixedSystem U V free corners).toScoped (T.kinds i) (T.stages i.castSucc) (T.stages i.succ))
    (hproper : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((T.stages k).domains y).card → linearKernel ((T.stages k).operation y)≠⊤)
    (hnontrivial : ∃ y∈(mixedSystem U V free corners).toScoped.vars,1<((T.stages k).domains y).card)
    (base : Fin (T.length+1)) (hbase : base≤k)
    (hbound : T.profileRank base≤bound) (h97 : SmallerNonlinearIH w bound) :
    (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty := by
  have hbody := (ClosedDomains.projected_reduction_types U V free corners hF).1
  have hFsub : ∀ y,F.domains y⊆A (mixedParent free y) := fun y =>
    (hF.1 y).trans (T.stage_subset_original (Fin.last T.length) y)
  have hone := (projected_scoped_oneConsistent U V free hV corners F hFsub honeF).1
  have hne := (ClosedDomains.projected_nonempty U V free corners F hneF).1
  have hancestor := T.domains_subset_earlier_stage k (Fin.last T.length) (Fin.le_last _)
  exact HasReductionType.central_preserves_of_linear_ancestor
    (P := U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains)
    hbody rfl hw hr htables hsub.cycleConsistent hsub.irreducible hsat hne hone
    (fun x _ => hno (.inl x) (Finset.mem_univ _))
    (mixedSystem U V free corners).toScoped.vars (T.stages k) Sum.inl
    (fun _ _ => Finset.mem_univ _) (fun x _ => hancestor (.inl x)) hproper hnontrivial
    ((T.profileRank_le_at_of_minimal_prefix hw hr base k hbase hprefix).trans hbound) h97

theorem mixed_pc_body_preserves_of_saved_ancestor
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (F : ClosedDomains (X := MixedVariable free) w)
    (hF : HasReductionType (mixedSystem U V free corners).toScoped .pc
      (T.stages (Fin.last T.length)) F)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈U.toScoped.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains).HasSubdirectSolutions)
    (hsat : (U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains).Solutions.Nonempty)
    (honeF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent)
    (hneF : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains)
    (k : Fin (T.length+1))
    (hprefix : ∀ i : Fin T.length,i.succ≤k → IsMinimalReductionOfType
      (mixedSystem U V free corners).toScoped (T.kinds i) (T.stages i.castSucc) (T.stages i.succ))
    (hproper : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((T.stages k).domains y).card → linearKernel ((T.stages k).operation y)≠⊤)
    (hnontrivial : ∃ y∈(mixedSystem U V free corners).toScoped.vars,1<((T.stages k).domains y).card)
    (base : Fin (T.length+1)) (hbase : base≤k)
    (hbound : T.profileRank base≤bound) (h97 : SmallerNonlinearIH w bound) :
    (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty := by
  have hbody := (ClosedDomains.projected_reduction_types U V free corners hF).1
  have hFsub : ∀ y,F.domains y⊆A (mixedParent free y) := fun y =>
    (hF.1 y).trans (T.stage_subset_original (Fin.last T.length) y)
  have hone := (projected_scoped_oneConsistent U V free hV corners F hFsub honeF).1
  have hne := (ClosedDomains.projected_nonempty U V free corners F hneF).1
  have hancestor := T.domains_subset_earlier_stage k (Fin.last T.length) (Fin.le_last _)
  exact HasReductionType.pc_preserves_of_linear_ancestor
    (P := U.toScoped.withDomains ((T.stages (Fin.last T.length)).originalPart free).domains)
    hbody rfl hw hr htables hsub.cycleConsistent hsub.irreducible hsat hne hone
    (mixedSystem U V free corners).toScoped.vars (T.stages k) Sum.inl
    (fun _ _ => Finset.mem_univ _) (fun x _ => hancestor (.inl x)) hproper hnontrivial
    ((T.profileRank_le_at_of_minimal_prefix hw hr base k hbase hprefix).trans hbound) h97

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

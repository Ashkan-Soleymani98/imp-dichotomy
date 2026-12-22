import ImpDichotomy.CSP.ParallelogramMixedInitialization
import ImpDichotomy.CSP.ParallelogramMixedTerminal

/-! # The literal finite-history state used in the three-copy contradiction

The base is the source-final stage. All domain, rank, body-history and
replacement-solution invariants are actual checked predicates. Unsatisfiability
of the original whole instance is retained at that unchanged base stage.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

structure MixedHistoryState
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base bound : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w) : Prop where
  base_le : base≤S.length
  metadata : MixedHistoryMetadata U V free corners base S
  body_history : MixedBodyHistory U V free corners base S
  base_bound : S.profileRank ⟨base,Nat.lt_succ_of_le base_le⟩≤bound
  base_pull : ∀ z,(S.stages ⟨base,Nat.lt_succ_of_le base_le⟩).domains (replacementEmbedding free z)=
    (S.stages ⟨base,Nat.lt_succ_of_le base_le⟩).domains (.inl (parent free z))
  replacement_sat : ((replacement U V free corners).toScoped.withDomains
    ((S.stages (Fin.last S.length)).replacementPart free).domains).Solutions.Nonempty
  whole_unsat : ¬((whole U V).toScoped.withDomains
    ((S.stages ⟨base,Nat.lt_succ_of_le base_le⟩).originalPart free).domains).Solutions.Nonempty

theorem initial_mixed_history_state
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (hS : S.IsMinimal)
    (hbody : (U.toScoped.withDomains (S.stages (Fin.last S.length)).domains).HasSubdirectSolutions)
    (hphi : ((replacement U V free corners).toScoped.withDomains
      ((ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV S).stages
        (Fin.last S.length)).domains).Solutions.Nonempty)
    (hunsat : ¬((whole U V).toScoped.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty) :
    MixedHistoryState U V free corners S.length (S.profileRank (Fin.last S.length))
      (ReductionStrategy.parallelogramMixedStrategy U V free corners hinjU hinjV S) := by
  obtain ⟨_,hmeta,hbodyHistory,hrank,_,hphiT,hpull,hunsatT⟩ :=
    initial_mixed_history_bundle U V free corners hinjU hinjV S hS hbody hphi hunsat
  refine ⟨le_refl _,hmeta,hbodyHistory,?_,hpull,hphiT,hunsatT⟩
  exact hrank.le

theorem MixedHistoryState.exists_nontrivial_free
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base bound : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (state : MixedHistoryState U V free corners base bound S) :
    ∃ x : free,1<((S.stages (Fin.last S.length)).domains (.inl x.val)).card := by
  by_contra hbad
  push_neg at hbad
  have hsingle : ∀ x : free,((S.stages (Fin.last S.length)).domains (.inl x.val)).card≤1 :=
    hbad
  obtain ⟨φ,hφ⟩ := mixed_terminal_whole_solution U V free hV corners S hsingle
    state.metadata.body_nonempty state.replacement_sat
  apply state.whole_unsat
  refine ⟨φ,?_,hφ.2⟩
  intro x
  exact S.domains_subset_earlier_stage ⟨base,Nat.lt_succ_of_le state.base_le⟩
    (Fin.last S.length) (Fin.le_last _) (.inl x.val) (hφ.1 x)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

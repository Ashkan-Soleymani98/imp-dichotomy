import ImpDichotomy.CSP.ParallelogramMixedStateProgress
import ImpDichotomy.CSP.MaximalReductionHistories

/-! # The full literal three-copy theorem from the earlier/current 9.7 IH

The original minimal source prefix is retained. Its actual final stage
is the fixed induction base. The constructed nonlinear and linear steps
extend every valid surrounding history, contradicting the literal mass
bound. Only the precise already-earlier nonlinear induction remains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n r m l : ℕ}
    {w : (Fin r → D) → D} {A : Fin n → Finset D}

theorem replacement_unsatisfiable_of_earlier_nonlinear
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (source : ReductionStrategy (whole U V).toScoped w) (hsource : source.IsMinimal)
    (hbody : (U.toScoped.withDomains (source.stages (Fin.last source.length)).domains).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains (source.stages (Fin.last source.length)).domains).Solutions.Nonempty)
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (source.profileRank (Fin.last source.length)+1)) :
    ¬((replacement U V free corners).toScoped.withDomains
      ((ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV source).stages
        (Fin.last source.length)).domains).Solutions.Nonempty := by
  intro hphi
  classical
  let B : ClosedDomains (X := Fin n) w := ⟨A,hA⟩
  let eMixed := Fintype.equivFin (MixedVariable free)
  let eReplace := Fintype.equivFin (Variable free)
  have hMixed := mixed_initial_numbered_consistency B U V source hinjU hinjV hcycle hirr free corners eMixed
  have hReplace := replacement_initial_numbered_consistency B U V source hinjU hinjV hcycle hirr free corners eReplace
  let valid : ReductionStrategy (mixedSystem U V free corners).toScoped w → Prop :=
    MixedHistoryState U V free corners source.length (source.profileRank (Fin.last source.length))
  have hvalid : ∃ S,valid S :=
    ⟨_,initial_mixed_history_state U V free corners hinjU hinjV source hsource hbody hphi hunsat⟩
  obtain ⟨S,hS,hmax⟩ := ReductionStrategy.exists_maximal_history valid hvalid
  obtain ⟨T,hT,hlen⟩ := hS.exists_extension U V hA hU hVclosed free hV corners hinjU hinjV
    eMixed eReplace hMixed.1 hReplace.1 hReplace.2 source.length S hw hr h97
  have hle := hmax T hT
  omega

theorem threeCopyUnsat_of_earlier_nonlinear
    (U : System (Fin n) (fun x => (A x : Set D)) m)
    (V : System (Fin n) (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (source : ReductionStrategy (whole U V).toScoped w) (hsource : source.IsMinimal)
    (hbody : (U.toScoped.withDomains (source.stages (Fin.last source.length)).domains).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains (source.stages (Fin.last source.length)).domains).Solutions.Nonempty)
    (free : Finset (Fin n)) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (source.profileRank (Fin.last source.length)+1)) :
    ThreeCopyUnsat U V
      (fun x => {a : (A x : Set D) | a.val∈(source.stages (Fin.last source.length)).domains x}) free := by
  intro corners _
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hphi
  apply replacement_unsatisfiable_of_earlier_nonlinear U V hA hU hVclosed hinjU hinjV hcycle hirr
    source hsource hbody hunsat free hV corners hw hr h97
  apply ((replacement U V free corners).toScoped_withDomains_solutions_nonempty_iff _ ?_).mpr
  · exact hphi
  · intro z
    exact source.stage_subset_original (Fin.last source.length) (parent free z)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

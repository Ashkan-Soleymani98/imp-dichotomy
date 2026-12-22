import ImpDichotomy.CSP.NativeParallelogramNumbering
import ImpDichotomy.CSP.NativeParallelogramSolutionEquivalences

/-!
# The literal source 9.9 three-copy theorem on arbitrary finite names

The finite numbering is internal to the proof. The public conclusion
uses the original body, background, free names and final source domains.
The only induction premise is the same earlier nonlinear IH at the
original source-final profile rank plus one.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem threeCopyUnsat_finite_of_earlier_nonlinear
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (source : ReductionStrategy (whole U V).toScoped w) (hsource : source.IsMinimal)
    (hbody : (U.toScoped.withDomains (source.stages (Fin.last source.length)).domains).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains (source.stages (Fin.last source.length)).domains).Solutions.Nonempty)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (source.profileRank (Fin.last source.length)+1)) :
    ThreeCopyUnsat U V
      (fun x => {a : (A x : Set D) | a.val∈(source.stages (Fin.last source.length)).domains x}) free := by
  classical
  let e := Fintype.equivFin X
  let numbered := wholeRenameStrategy U V hinjU hinjV source e
  have hinj := whole_scope_injective U V hinjU hinjV
  have hcover : ExpandedCovering (whole U V) e.symm
      (whole (U.renameVariables e) (V.renameVariables e)) := by
    rw [←whole_renameVariables]
    exact (whole U V).renameVariables_cover e hinj
  have hc := (whole U V).nativeCover_pathCycle_irreducible
    (⟨A,hA⟩ : ClosedDomains w) source hinj hcycle hirr e.symm
    (whole (U.renameVariables e) (V.renameVariables e)) hcover
  have hminimal : numbered.IsMinimal :=
    wholeRenameStrategy_minimal U V hinjU hinjV source e hsource
  have hbody' : ((U.renameVariables e).toScoped.withDomains
      (numbered.stages (Fin.last numbered.length)).domains).HasSubdirectSolutions :=
    U.rename_withDomains_hasSubdirectSolutions e _
      (source.stage_subset_original (Fin.last source.length)) hbody
  have hunsat' : ¬((whole (U.renameVariables e) (V.renameVariables e)).toScoped.withDomains
      (numbered.stages (Fin.last numbered.length)).domains).Solutions.Nonempty := by
    intro hs
    apply hunsat
    apply ((whole U V).toScoped_rename_withDomains_solutions_nonempty_iff e _
      (source.stage_subset_original (Fin.last source.length))).mp
    rwa [whole_renameVariables]
  have hV' : ∀ j i,((V.renameVariables e).constraint j).scope i∈free.map e.toEmbedding := by
    intro j i
    exact Finset.mem_map.mpr ⟨(V.constraint j).scope i,hV j i,rfl⟩
  have h97' : SmallerNonlinearIH w
      (numbered.profileRank (Fin.last numbered.length)+1) := by
    rw [wholeRenameStrategy_profileRank U V hinjU hinjV source e]
    exact h97
  have hcopy := threeCopyUnsat_of_earlier_nonlinear
    (U.renameVariables e) (V.renameVariables e) (fun y => hA (e.symm y))
    (U.renameVariables_preserved e hU) (V.renameVariables_preserved e hVclosed)
    (U.renameVariables_scope_injective e hinjU) (V.renameVariables_scope_injective e hinjV)
    hc.1 hc.2 numbered hminimal hbody' hunsat' (free.map e.toEmbedding) hV' hw hr h97'
  intro corners _
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hs
  have hn := (replacement_rename_restricted_solutions_nonempty_iff U V e
    (source.stages (Fin.last source.length)).domains free corners).mpr hs
  have he := hcopy (transportedCorners e free corners)
  change (replacement (U.renameVariables e) (V.renameVariables e) (free.map e.toEmbedding)
      (transportedCorners e free corners)).restrictedSolutions
    (fun z => {a : (A (e.symm (parent (free.map e.toEmbedding) z)) : Set D) |
      a.val∈(source.stages (Fin.last source.length)).domains
        (e.symm (parent (free.map e.toEmbedding) z))})=∅ at he
  rw [he] at hn
  exact Set.not_nonempty_empty hn

theorem replacement_unsatisfiable_finite_of_earlier_nonlinear
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (source : ReductionStrategy (whole U V).toScoped w) (hsource : source.IsMinimal)
    (hbody : (U.toScoped.withDomains (source.stages (Fin.last source.length)).domains).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains (source.stages (Fin.last source.length)).domains).Solutions.Nonempty)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (source.profileRank (Fin.last source.length)+1)) :
    ¬((replacement U V free corners).toScoped.withDomains
      ((ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV source).stages
        (Fin.last source.length)).domains).Solutions.Nonempty := by
  intro hs
  have hcopy := threeCopyUnsat_finite_of_earlier_nonlinear U V hA hU hVclosed
    hinjU hinjV hcycle hirr source hsource hbody hunsat free hV hw hr h97
  have hn := ((replacement U V free corners).toScoped_withDomains_solutions_nonempty_iff _
    (fun z => source.stage_subset_original (Fin.last source.length) (parent free z))).mp hs
  rw [hcopy corners] at hn
  exact Set.not_nonempty_empty hn

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

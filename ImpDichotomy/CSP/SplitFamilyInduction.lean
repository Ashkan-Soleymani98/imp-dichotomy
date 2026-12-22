import ImpDichotomy.CSP.SplitCongruenceFamilyContradiction
import ImpDichotomy.CSP.SplitCongruenceFamilySupports
import ImpDichotomy.CSP.NativeExpandedThreeCopies
import ImpDichotomy.CSP.NativeRestrictedSubdirectCompleteness

/-! # The actual source 9.9 discharge for congruence-cover families -/

namespace ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

open Algebra Relations OrbitCover FreeSystemGluing ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : ClosedDomains (X := X) w}
    {P : System X (fun x => (A.domains x : Set D)) m} {x : X}

theorem selected_threeCopyUnsat_of_strategy
    (S : ReductionStrategy P.toScoped w) (hS : S.IsMinimal)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (c d e : OperationCongruence (A.operation x))
    (Q : System (SplitVariable.Variable x)
      (fun z => (A.domains (SplitVariable.parent x z) : Set D)) l)
    (hQexpanded : ExpandedCovering P (SplitVariable.parent x) Q)
    (hQpreserved : Q.PreservedBy (fun z => A.operation (SplitVariable.parent x z)))
    (hQinj : ∀ j,Function.Injective (Q.constraint j).scope)
    (B : Finset (A.domains x : Set D))
    (hDx : {a : (A.domains x : Set D) | a.val∈(S.stages (Fin.last S.length)).domains x}=↑B)
    (σ : Fin 2≃Fin 2) (U : Set (Fin 2 → B))
    (hQimage : ∀ a,a∈U ↔ ∃ s∈Q.restrictedSolutions
      (fun z => {a : (A.domains (SplitVariable.parent x z) : Set D) |
        a.val∈(S.stages (Fin.last S.length)).domains (SplitVariable.parent x z)}),
      ∀ i,s (shared σ i)=(a i).val)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (S.profileRank (Fin.last S.length)+1)) :
    CongruenceMerge.SelectedThreeCopyUnsat c d e B U := by
  classical
  let domains := fun y => {a : (A.domains y : Set D) |
    a.val∈(S.stages (Fin.last S.length)).domains y}
  have hne : ∀ y,(domains y).Nonempty := by
    intro y
    obtain ⟨a,ha⟩ := S.nonempty (Fin.last S.length) y (Finset.mem_univ _)
    exact ⟨⟨a,S.stage_subset_original (Fin.last S.length) y ha⟩,ha⟩
  intro K j corners _
  let C := bodies (A := fun y => (A.domains y : Set D)) (x := x) c d e K σ
  let U' := Parented.body C j
  let V' := Parented.background C j Q
  let parentMap := Parented.parent C
  have hCexpanded : ∀ q,ExpandedCovering P (C q).parent (C q).system := by
    intro q
    exact CongruenceMerge.familyBody_expanded (A := fun y => (A.domains y : Set D)) (x := x) c d e P _ _ _ (K.cover q)
  have hCinj : ∀ q t,Function.Injective ((C q).system.constraint t).scope := by
    intro q
    exact CongruenceMerge.familyBody_scope_injective (A := fun y => (A.domains y : Set D)) (x := x) c d e _ _ _ (K.cover q)
  have hCpreserved : ∀ q,(C q).system.PreservedBy (fun y => A.operation ((C q).parent y)) := by
    intro q
    exact CongruenceMerge.familyBody_preserved (A := fun y => (A.domains y : Set D)) (x := x) c d e _ _ _ (K.cover q)
  have hparent : Function.Surjective parentMap := by
    apply Parented.parent_surjective C
    intro y
    by_cases hy : y=x
    · subst y
      exact ⟨.inl 0,rfl⟩
    · exact ⟨.inr ⟨y,hy⟩,rfl⟩
  have hcover : ExpandedCovering P parentMap (NativeParallelogram.whole U' V') :=
    Parented.whole_expanded C P hCexpanded j Q hQexpanded
  have hbody : (U'.toScoped.withDomains
      (fun z => (S.stages (Fin.last S.length)).domains (parentMap z))).HasSubdirectSolutions := by
    apply (U'.toScoped_withDomains_hasSubdirectSolutions_iff _
      (fun z => S.stage_subset_original (Fin.last S.length) (parentMap z))).mpr
    intro z a
    obtain ⟨t,ht,htz⟩ := selected_body_pointwise_support (A := fun y => (A.domains y : Set D)) (x := x) c d e K σ domains hne hDx j z a.val a.property
    exact ⟨fun y => ⟨t y,ht.2 y⟩,ht.1,Subtype.ext htz⟩
  have hunsat : ¬((NativeParallelogram.whole U' V').toScoped.withDomains
      (fun z => (S.stages (Fin.last S.length)).domains (parentMap z))).Solutions.Nonempty := by
    intro hs
    have ht := ((NativeParallelogram.whole U' V').toScoped_withDomains_solutions_nonempty_iff _
      (fun z => S.stage_subset_original (Fin.last S.length) (parentMap z))).mp hs
    have he := whole_unsatisfiable (A := fun y => (A.domains y : Set D)) (x := x) c d e K σ domains hDx j Q
      (fun a ha => (hQimage a).mpr ha)
    rw [he] at ht
    exact Set.not_nonempty_empty ht
  have hcopy := NativeParallelogram.expanded_threeCopyUnsat_of_earlier_nonlinear A.closed S hS
    hinj hcycle hirr parentMap hparent U' V' hcover
    (Parented.code_body_preserved C (fun y => A.operation y) hCpreserved j)
    (Parented.code_background_preserved C (fun y => A.operation y) hCpreserved j Q hQpreserved)
    (Parented.code_body_scope_injective C (shared_injective σ) hCinj j)
    (Parented.code_background_scope_injective C (shared_injective σ) hCinj j Q hQinj)
    hbody hunsat (selectedFree (A := fun z => (A.domains (SplitVariable.parent x z) : Set D))
      (shared σ) (fun q => (C q).bundle) j)
    (selectedBackground_scopes_free (shared σ) (fun q => (C q).bundle) j Q) hw hr h97
  exact replacement_disjoint_of_threeCopy_unsat (A := fun y => (A.domains y : Set D)) (x := x) c d e K σ domains hDx j Q
    (fun a ha => (hQimage a).mp ha) corners (hcopy _)

end ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

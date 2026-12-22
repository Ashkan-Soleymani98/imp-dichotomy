import ImpDichotomy.CSP.ParallelogramMixedBaseCorners
import ImpDichotomy.CSP.MixedHistoryThreeCorners

/-! # Actual current-body feasibility of the chosen linear free classes

The complete post-base body history supplies all propagation witnesses.
The replacement supplies three actual base corners. The current-carrier
homomorphisms transport the chosen linear classes into that history.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem mixed_linear_boundary_feasible
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1)) (history : MixedBodyHistory U V free corners base.val S)
    (hbase : ∀ z,(S.stages base).domains (replacementEmbedding free z)=
      (S.stages base).domains (.inl (parent free z)))
    (L : ClosedDomains (X := MixedVariable free) w)
    (hL : IsMinimalReductionOfType (mixedSystem U V free corners).toScoped .linear
      (S.stages (Fin.last S.length)) L)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hsat : ((replacement U V free corners).toScoped.withDomains (L.replacementPart free).domains).Solutions.Nonempty) :
    ∃ row∈U.Solutions,
      (∀ x,(row x).val∈(S.stages (Fin.last S.length)).domains (.inl x)) ∧
      ∀ x∈free,(row x).val∈L.domains (.inl x) := by
  classical
  let v := fun x => (S.stages base).operation (.inl x)
  let chain := bodyDomainChain U V free corners S base hw hr
  let target := fun x => {a : ((S.stages base).domains (.inl x) : Set D) |
    a.val∈L.domains (.inl x)}
  have hv : ∀ x,IsSpecialWeakNearUnanimity (v x) := fun x =>
    restrictedOperation_isSpecialWeakNearUnanimity ((S.stages base).closed (.inl x)) hw
  have htarget : UniformStructuralFamily .linear
      (fun x => restrictedOperation (chain.closed (Fin.last (S.length-base.val)) x))
      (fun x => {a : chain.domains (Fin.last (S.length-base.val)) x | a.val∈target x}) := by
    have hfamily : UniformStructuralFamily .linear
        (fun x => (S.stages (Fin.last S.length)).operation (.inl x))
        (fun x => (S.stages (Fin.last S.length)).relative L (.inl x)) :=
      fun x => (hL.1.2 (.inl x) (Finset.mem_univ _)).2.2
    exact UniformStructuralFamily.pullback _ _
      (fun x => restrictedOperation_isSpecialWeakNearUnanimity
        (chain.closed (Fin.last (S.length-base.val)) x) (hv x)) hr
      (bodyCurrentHom U V free corners S base hw hr)
      (bodyCurrentHom_surjective U V free corners S base hw hr) _ hfamily
  have htargetne : ∀ x,(target x).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := (hL.2 (.inl x) (Finset.mem_univ _)).1
    refine ⟨⟨a.val,S.domains_subset_earlier_stage base (Fin.last S.length) (Fin.le_last _)
      (.inl x) a.property⟩,ha⟩
  have htargetsub : ∀ x,target x⊆chain.domains (Fin.last (S.length-base.val)) x := by
    intro x a ha
    rw [bodyDomainChain_last_domains]
    exact hL.1.1 (.inl x) ha
  obtain ⟨a,b,ha,hab,hba,hbb⟩ := base_corners_of_replacement_solution U V free corners S base
    L hL.1.1 hbase hsat
  have hblock : ((corners.toFinset : Finset free) : Set free)=corners := Set.coe_toFinset corners
  have hsplice (u v : ∀ x : free,((S.stages base).domains (.inl x.val) : Set D)) :
      splice ((corners.toFinset : Finset free) : Set free) u v=splice corners u v := by
    funext x
    by_cases hx : x∈corners
    · have hx' : x∈((corners.toFinset : Finset free) : Set free) := hblock.symm ▸ hx
      simp only [Relations.splice,if_pos hx,if_pos hx']
    · have hx' : x∉((corners.toFinset : Finset free) : Set free) := by simpa only [hblock] using hx
      simp only [Relations.splice,if_neg hx,if_neg hx']
  have hR := bodyBaseRelation_closed U V free corners S base hA hU
  obtain ⟨row,hrow,hrowCurrent,hrowFree⟩ := mixed_history_three_corner_realization v hv hr chain hR
    (history.chain_feasible U V free corners S base hw hr)
    (history.chain_subdirect U V free corners S base hw hr) free target htarget htargetne htargetsub
    (history.chain_linear_images U V free corners S base hw hr) corners.toFinset a b ha
    (by rw [hsplice];exact hba) (by rw [hsplice];exact hab) hbb
  refine ⟨bodyBaseInclusion U V free corners S base row,hrow,?_,?_⟩
  · intro x
    have h := hrowCurrent x
    change row x∈(bodyDomainChain U V free corners S base hw hr).domains
      (Fin.last (S.length-base.val)) x at h
    rw [bodyDomainChain_last_domains] at h
    exact h
  · intro x hx
    exact hrowFree x hx

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

import ImpDichotomy.CSP.ParallelogramMixedBodyCurrent
import ImpDichotomy.CSP.NativeParallelogramSemantics
import ImpDichotomy.CSP.NativeParallelogramDomains

/-! # Three actual base-body corners from the replacement solution

The base domains at copied names are the literal original parent domains.
Every later replacement value therefore lies in its actual base carrier.
The three native body rows give the required corners of the base relation;
the retained first boundary lies in the chosen new free domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

variable (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1))

def firstBodyBaseBoundary (v : ∀ z,(A (parent free z) : Set D))
    (hv : ∀ z,(v z).val∈(S.stages base).domains (.inl (parent free z))) :
    ∀ x : free,((S.stages base).domains (.inl x.val) : Set D) :=
  fun x => ⟨(v (.inl x)).val,hv (.inl x)⟩

def secondBodyBaseBoundary (v : ∀ z,(A (parent free z) : Set D))
    (hv : ∀ z,(v z).val∈(S.stages base).domains (.inl (parent free z))) :
    ∀ x : free,((S.stages base).domains (.inl x.val) : Set D) :=
  fun x => ⟨(v (.inr (.inl x))).val,hv (.inr (.inl x))⟩

theorem native_base_corner_mem (v : ∀ z,(A (parent free z) : Set D))
    (hsol : v∈(replacement U V free corners).Solutions)
    (hv : ∀ z,(v z).val∈(S.stages base).domains (.inl (parent free z))) (q : Fin 3) :
    corner (A := fun x => ((S.stages base).domains (.inl x) : Set D)) free corners
      (firstBodyBaseBoundary U V free corners S base v hv)
      (secondBodyBaseBoundary U V free corners S base v hv) q ∈
        projectRelation (bodyBaseRelation U V free corners S base) free := by
  have hrows := (solutions_iff U V free corners v).mp hsol
  have hdom : ∀ x,(rowRead (A := fun x => (A x : Set D)) free corners q v x).val∈(S.stages base).domains (.inl x) :=
    rowRead_domains (fun x => {a : (A x : Set D) | a.val∈(S.stages base).domains (.inl x)})
      free corners v hv q
  let row : ∀ x,((S.stages base).domains (.inl x) : Set D) :=
    fun x => ⟨(rowRead (A := fun x => (A x : Set D)) free corners q v x).val,hdom x⟩
  have hrow : row∈bodyBaseRelation U V free corners S base := by
    change bodyBaseInclusion U V free corners S base row∈U.Solutions
    have heq : bodyBaseInclusion U V free corners S base row=
        rowRead (A := fun x => (A x : Set D)) free corners q v := by
      funext x
      exact Subtype.ext rfl
    rw [heq]
    exact hrows.1 q
  refine ⟨row,hrow,?_⟩
  funext x
  apply Subtype.ext
  have h := congrArg Subtype.val (rowRead_free (A := fun x => (A x : Set D)) free corners v q x)
  fin_cases q <;> by_cases hx : x∈corners
  all_goals
    simpa [row,corner,splice,hx,firstBodyBaseBoundary,secondBodyBaseBoundary,
      firstBoundary,secondBoundary] using h

theorem base_corners_of_replacement_solution
    (L : ClosedDomains (X := MixedVariable free) w)
    (hL : (S.stages (Fin.last S.length)).subset L)
    (hbase : ∀ z,(S.stages base).domains (replacementEmbedding free z)=
      (S.stages base).domains (.inl (parent free z)))
    (hsat : ((replacement U V free corners).toScoped.withDomains (L.replacementPart free).domains).Solutions.Nonempty) :
    ∃ a b : ∀ x : free,((S.stages base).domains (.inl x.val) : Set D),
      (∀ x,(a x).val∈L.domains (.inl x.val)) ∧
      splice corners a b∈projectRelation (bodyBaseRelation U V free corners S base) free ∧
      splice corners b a∈projectRelation (bodyBaseRelation U V free corners S base) free ∧
      b∈projectRelation (bodyBaseRelation U V free corners S base) free := by
  have hsub : ∀ z,(L.replacementPart free).domains z⊆A (parent free z) := by
    intro z a ha
    have h : a∈A (mixedParent free (replacementEmbedding free z)) :=
      S.stage_subset_original (Fin.last S.length) (replacementEmbedding free z) (hL _ ha)
    simpa only [mixedParent_embedding] using h
  obtain ⟨v,hv⟩ := ((replacement U V free corners).toScoped_withDomains_solutions_nonempty_iff _ hsub).mp hsat
  have hvbase : ∀ z,(v z).val∈(S.stages base).domains (.inl (parent free z)) := by
    intro z
    rw [← hbase z]
    exact S.domains_subset_earlier_stage base (Fin.last S.length) (Fin.le_last _)
      (replacementEmbedding free z) (hL _ (hv.2 z))
  refine ⟨firstBodyBaseBoundary U V free corners S base v hvbase,
    secondBodyBaseBoundary U V free corners S base v hvbase,fun x => hv.2 (.inl x),?_,?_,?_⟩
  · simpa only [corner,if_pos] using native_base_corner_mem U V free corners S base v hv.1 hvbase 0
  · simpa only [corner,if_neg (by decide : (1 : Fin 3)≠0),if_pos] using
      native_base_corner_mem U V free corners S base v hv.1 hvbase 1
  · simpa only [corner,if_neg (by decide : (2 : Fin 3)≠0),if_neg (by decide : (2 : Fin 3)≠1)] using
      native_base_corner_mem U V free corners S base v hv.1 hvbase 2

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

import ImpDichotomy.CSP.ParallelogramMixedBodyHistoryViews
import ImpDichotomy.CSP.StrategySuffixes
import ImpDichotomy.CSP.StrategyDomainChains

/-! # The actual post-base body chain in its literal base carriers -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

variable (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1))

def bodyBaseInclusion (row : ∀ x,((S.stages base).domains (.inl x) : Set D)) :
    ∀ x,(A x : Set D) :=
  fun x => ⟨(row x).val,S.stage_subset_original base (.inl x) (row x).property⟩

def bodyBaseRelation : Set (∀ x,((S.stages base).domains (.inl x) : Set D)) :=
  {row | bodyBaseInclusion U V free corners S base row∈U.Solutions}

def bodyDomainChain (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) :
    StructuralDomainChain (fun x => (S.stages base).operation (.inl x)) (S.length-base.val) :=
  (S.suffix base.val (Nat.le_of_lt_succ base.isLt)).domainChain hw hr Sum.inl
    (fun _ => Finset.mem_univ _)

def bodyHistoryIndex (i : Fin (S.length-base.val+1)) : Fin (S.length+1) :=
  ⟨base.val+i.val,by have := i.isLt; have := base.isLt; omega⟩

theorem bodyBaseRelation_closed
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x))) :
    IsSubuniverse (Relations.productOperation (fun x => (S.stages base).operation (.inl x)))
      (bodyBaseRelation U V free corners S base) := by
  intro rows hrows
  exact System.solutions_closed hU (fun q => bodyBaseInclusion U V free corners S base (rows q)) hrows

theorem MixedBodyHistory.chain_feasible
    (hS : MixedBodyHistory U V free corners base.val S)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (i : Fin (S.length-base.val+1)) :
    ∃ row∈bodyBaseRelation U V free corners S base,
      ∀ x,row x∈(bodyDomainChain U V free corners S base hw hr).domains i x := by
  let j := bodyHistoryIndex U V free corners S base i
  have hbase : base≤j := by change base.val≤base.val+i.val; omega
  obtain ⟨row,hrow,hdom⟩ := hS.native_feasible U V free corners base.val S j (by exact hbase)
  let value : ∀ x,((S.stages base).domains (.inl x) : Set D) := fun x =>
    ⟨(row x).val,S.domains_subset_earlier_stage base j hbase (.inl x) (hdom x)⟩
  have hvalue : bodyBaseInclusion U V free corners S base value=row := by
    funext x
    exact Subtype.ext rfl
  refine ⟨value,?_,?_⟩
  · change bodyBaseInclusion U V free corners S base value∈U.Solutions
    rw [hvalue]
    exact hrow
  · intro x
    exact hdom x

theorem MixedBodyHistory.chain_subdirect
    (hS : MixedBodyHistory U V free corners base.val S)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (i : Fin (S.length-base.val+1)) (x : X)
    (a : ((S.stages base).domains (.inl x) : Set D))
    (ha : a∈(bodyDomainChain U V free corners S base hw hr).domains i x) :
    ∃ row∈bodyBaseRelation U V free corners S base,
      (∀ q,row q∈(bodyDomainChain U V free corners S base hw hr).domains i q) ∧ row x=a := by
  let j := bodyHistoryIndex U V free corners S base i
  have hbase : base≤j := by change base.val≤base.val+i.val; omega
  let a' : (A x : Set D) := ⟨a.val,S.stage_subset_original base (.inl x) a.property⟩
  obtain ⟨row,hrow,hdom,hrowx⟩ := hS.native_subdirect U V free corners base.val S j
    (by exact hbase) x a' ha
  let value : ∀ q,((S.stages base).domains (.inl q) : Set D) := fun q =>
    ⟨(row q).val,S.domains_subset_earlier_stage base j hbase (.inl q) (hdom q)⟩
  have hvalue : bodyBaseInclusion U V free corners S base value=row := by
    funext q
    exact Subtype.ext rfl
  refine ⟨value,?_,fun q => hdom q,?_⟩
  · change bodyBaseInclusion U V free corners S base value∈U.Solutions
    rw [hvalue]
    exact hrow
  · have hval : (row x).val=a.val := congrArg Subtype.val hrowx
    exact Subtype.ext hval

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

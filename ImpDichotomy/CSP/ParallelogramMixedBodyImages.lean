import ImpDichotomy.CSP.ParallelogramMixedBodyChains

/-! # Literal post-base linear image equations in the actual base carriers -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem MixedBodyHistory.chain_linear_images
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1)) (hS : MixedBodyHistory U V free corners base.val S)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (k : Fin (S.length-base.val))
    (hk : (bodyDomainChain U V free corners S base hw hr).kinds k=.linear)
    (x : X) (hx : x∉free) :
    (bodyDomainChain U V free corners S base hw hr).domains k.succ x=
      restrictedCoordinateImage (bodyBaseRelation U V free corners S base)
        (fun q => if q∈free then (bodyDomainChain U V free corners S base hw hr).domains k.succ q
          else (bodyDomainChain U V free corners S base hw hr).domains k.castSucc q) x := by
  let j : Fin S.length := ⟨base.val+k.val,by have := base.isLt; have := k.isLt; omega⟩
  have hbase : base≤j.castSucc := by change base.val≤base.val+k.val; omega
  have hk' : S.kinds j=.linear := hk
  have himage := hS.linear_images j hbase hk' x hx
  change {a : ((S.stages base).domains (.inl x) : Set D) | a.val∈(S.stages j.succ).domains (.inl x)}=
    restrictedCoordinateImage (bodyBaseRelation U V free corners S base)
      (fun q => if q∈free then {a : ((S.stages base).domains (.inl q) : Set D) |
          a.val∈(S.stages j.succ).domains (.inl q)}
        else {a : ((S.stages base).domains (.inl q) : Set D) |
          a.val∈(S.stages j.castSucc).domains (.inl q)}) x
  apply Set.ext
  intro a
  let a' : (A x : Set D) := ⟨a.val,S.stage_subset_original base (.inl x) a.property⟩
  constructor
  · intro ha
    have ha' : a'∈{b : (A x : Set D) | b.val∈(S.stages j.succ).domains (.inl x)} := ha
    obtain ⟨row,hrow,hrowD,hrowx⟩ := (Set.ext_iff.mp himage a').mp ha'
    have hrowOld : ∀ q,(row q).val∈(S.stages j.castSucc).domains (.inl q) := by
      intro q
      by_cases hq : q∈free
      · exact (S.step j).1 (.inl q) (by simpa only [if_pos hq] using hrowD q)
      · simpa only [if_neg hq] using hrowD q
    let value : ∀ q,((S.stages base).domains (.inl q) : Set D) := fun q =>
      ⟨(row q).val,S.domains_subset_earlier_stage base j.castSucc hbase (.inl q) (hrowOld q)⟩
    have hvalue : bodyBaseInclusion U V free corners S base value=row := by
      funext q
      exact Subtype.ext rfl
    refine ⟨value,?_,?_,?_⟩
    · change bodyBaseInclusion U V free corners S base value∈U.Solutions
      rw [hvalue]
      exact hrow
    · intro q
      by_cases hq : q∈free
      · simpa only [if_pos hq] using hrowD q
      · simpa only [if_neg hq] using hrowD q
    · have hval : (row x).val=a.val := congrArg Subtype.val hrowx
      exact Subtype.ext hval
  · rintro ⟨row,hrow,hrowD,hrowx⟩
    let original := bodyBaseInclusion U V free corners S base row
    have hOriginal : original∈U.Solutions := hrow
    have hD : ∀ q,original q∈{b : (A q : Set D) |
        b.val∈if q∈free then (S.stages j.succ).domains (.inl q)
          else (S.stages j.castSucc).domains (.inl q)} := by
      intro q
      change (row q).val∈if q∈free then (S.stages j.succ).domains (.inl q)
        else (S.stages j.castSucc).domains (.inl q)
      by_cases hq : q∈free
      · simpa only [if_pos hq] using hrowD q
      · simpa only [if_neg hq] using hrowD q
    have hval : (row x).val=a.val := congrArg Subtype.val hrowx
    have hx' : original x=a' := Subtype.ext hval
    exact (Set.ext_iff.mp himage a').mpr ⟨original,hOriginal,hD,hx'⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

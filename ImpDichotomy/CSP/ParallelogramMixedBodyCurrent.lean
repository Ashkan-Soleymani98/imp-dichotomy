import ImpDichotomy.CSP.ParallelogramMixedBodyImages

/-! # The exact current carriers of the actual post-base body chain -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

variable (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1))

theorem bodyHistoryIndex_last :
    bodyHistoryIndex U V free corners S base (Fin.last (S.length-base.val))=Fin.last S.length := by
  apply Fin.ext
  change base.val+(S.length-base.val)=S.length
  have := base.isLt
  omega

theorem bodyDomainChain_domains (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (i : Fin (S.length-base.val+1)) (x : X) :
    (bodyDomainChain U V free corners S base hw hr).domains i x=
      {a : ((S.stages base).domains (.inl x) : Set D) |
        a.val∈(S.stages (bodyHistoryIndex U V free corners S base i)).domains (.inl x)} := rfl

theorem bodyDomainChain_last_domains (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (x : X) :
    (bodyDomainChain U V free corners S base hw hr).domains (Fin.last (S.length-base.val)) x=
      {a : ((S.stages base).domains (.inl x) : Set D) |
        a.val∈(S.stages (Fin.last S.length)).domains (.inl x)} := by
  rw [bodyDomainChain_domains,bodyHistoryIndex_last]

def bodyCurrentHom (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (x : X) :
    OperationHom (restrictedOperation ((bodyDomainChain U V free corners S base hw hr).closed
      (Fin.last (S.length-base.val)) x)) ((S.stages (Fin.last S.length)).operation (.inl x)) where
  toFun := fun a => ⟨a.val.val,by
    exact (Set.ext_iff.mp (bodyDomainChain_last_domains U V free corners S base hw hr x) a.val).mp a.property⟩
  map_operation := fun _ => Subtype.ext rfl

theorem bodyCurrentHom_injective (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (x : X) :
    Function.Injective (bodyCurrentHom U V free corners S base hw hr x) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : ((S.stages (Fin.last S.length)).domains (.inl x) : Set D) => z.val) hab

theorem bodyCurrentHom_surjective (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (x : X) :
    Function.Surjective (bodyCurrentHom U V free corners S base hw hr x) := by
  intro a
  let b : ((S.stages base).domains (.inl x) : Set D) :=
    ⟨a.val,S.domains_subset_earlier_stage base (Fin.last S.length) (Fin.le_last _) (.inl x) a.property⟩
  have hb : b∈(bodyDomainChain U V free corners S base hw hr).domains (Fin.last (S.length-base.val)) x := by
    rw [bodyDomainChain_last_domains]
    exact a.property
  exact ⟨⟨b,hb⟩,Subtype.ext rfl⟩

noncomputable def bodyCurrentEquiv (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (x : X) :
    ((bodyDomainChain U V free corners S base hw hr).domains (Fin.last (S.length-base.val)) x)≃
      ((S.stages (Fin.last S.length)).domains (.inl x) : Set D) :=
  Equiv.ofBijective (bodyCurrentHom U V free corners S base hw hr x)
    ⟨bodyCurrentHom_injective U V free corners S base hw hr x,
      bodyCurrentHom_surjective U V free corners S base hw hr x⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

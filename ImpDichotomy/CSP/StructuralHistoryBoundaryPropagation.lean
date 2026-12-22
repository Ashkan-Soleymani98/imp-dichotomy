import ImpDichotomy.CSP.StructuralDomainChainSuffixes
import ImpDichotomy.CSP.StrategyTreePropagation

/-!
# Boundary witnesses through an arbitrary nonlinear history step

The suffix is constructed in the actual current carriers. The input row
is restricted at that current stage, and the conclusion is restricted at
the next stage. Thus repeated applications of 8.26 never silently replace
the current body by its original unfiltered relation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] {A : I → Type} [∀ i,Fintype (A i)] {r n : ℕ}

theorem structural_history_boundary_step
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : StructuralDomainChain v n)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (hne : ∀ j,∃ row∈R,∀ i,row i∈S.domains j i)
    (hsub : ∀ j i,∀ a∈S.domains j i,
      ∃ row∈R,(∀ q,row q∈S.domains j q) ∧ row i=a)
    (free : Finset I) {kind : ReductionKind} (U : ∀ i,Set (A i))
    (hU : UniformStructuralFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈U i}))
    (hUne : ∀ i,(U i).Nonempty) (hUsub : ∀ i,U i⊆S.domains (Fin.last n) i)
    (k : Fin n) (hnonlinear : kind≠.linear ∨ S.kinds k≠.linear)
    (hprojection : ∃ row∈R,(∀ i,row i∈S.domains k.castSucc i) ∧ ∀ i∈free,row i∈U i) :
    ∃ row∈R,(∀ i,row i∈S.domains k.succ i) ∧ ∀ i∈free,row i∈U i := by
  classical
  have hk : k.val ≤ n := Nat.le_of_lt k.isLt
  let T := S.suffix hv hr k.val hk
  let B (i : I) := S.domains k.castSucc i
  let wB (i : I) := restrictedOperation (S.closed k.castSucc i)
  let R' := S.relationAt R k.castSucc
  let U' (i : I) : Set (B i) := {a | a.val∈U i}
  letI (i : I) : Fintype (B i) := Fintype.ofFinite _
  have hlast : StructuralDomainChain.offset k.val hk (Fin.last (n-k.val))=Fin.last n :=
    Fin.ext (Nat.add_sub_of_le hk)
  have hkind : T.kinds ⟨0,by omega⟩=S.kinds k := by
    change S.kinds ⟨k.val+0,_⟩=S.kinds k
    congr 1
  have hTne : ∀ j,∃ row∈R',∀ i,row i∈T.domains j i := by
    intro j
    obtain ⟨row,hrow,hrowS⟩ := hne (StructuralDomainChain.offset k.val hk j)
    have hle : k.castSucc ≤ StructuralDomainChain.offset k.val hk j := by
      change k.val ≤ k.val+j.val
      omega
    exact ⟨fun i => ⟨row i,S.domains_antitone _ _ hle i (hrowS i)⟩,hrow,hrowS⟩
  have hTsub : ∀ j i,∀ a∈T.domains j i,
      ∃ row∈R',(∀ q,row q∈T.domains j q) ∧ row i=a := by
    intro j i a ha
    obtain ⟨row,hrow,hrowS,hrowi⟩ := hsub (StructuralDomainChain.offset k.val hk j) i a.val ha
    have hle : k.castSucc ≤ StructuralDomainChain.offset k.val hk j := by
      change k.val ≤ k.val+j.val
      omega
    exact ⟨fun q => ⟨row q,S.domains_antitone _ _ hle q (hrowS q)⟩,hrow,hrowS,Subtype.ext hrowi⟩
  have hUne' : ∀ i,(U' i).Nonempty := by
    intro i
    obtain ⟨a,ha⟩ := hUne i
    exact ⟨⟨a,S.domains_antitone k.castSucc (Fin.last n) (Fin.le_last _) i (hUsub i ha)⟩,ha⟩
  have hUsub' : ∀ i,U' i⊆T.domains (Fin.last (n-k.val)) i := by
    intro i a ha
    change a.val∈S.domains (StructuralDomainChain.offset k.val hk (Fin.last (n-k.val))) i
    rw [hlast]
    exact hUsub i ha
  have hU' : UniformStructuralFamily kind
      (fun i => restrictedOperation (T.closed (Fin.last (n-k.val)) i))
      (fun i => {a : T.domains (Fin.last (n-k.val)) i | a.val∈U' i}) := by
    have hUoffset : UniformStructuralFamily kind
        (fun i => restrictedOperation (S.closed
          (StructuralDomainChain.offset k.val hk (Fin.last (n-k.val))) i))
        (fun i => {a : S.domains
          (StructuralDomainChain.offset k.val hk (Fin.last (n-k.val))) i | a.val∈U i}) := by
      exact Eq.mp (congrArg (fun j : Fin (n+1) => UniformStructuralFamily kind
        (fun i => restrictedOperation (S.closed j i))
        (fun i => {a : S.domains j i | a.val∈U i})) hlast.symm) hU
    exact UniformStructuralFamily.pullback _ _
      (fun i => restrictedOperation_isSpecialWeakNearUnanimity _
        (restrictedOperation_isSpecialWeakNearUnanimity _ (hv i))) hr
      (S.suffixStageHom k.val hk (Fin.last (n-k.val)))
      (S.suffixStageHom_surjective k.val hk (Fin.last (n-k.val))) _ hUoffset
  have hprojection' : ∃ row∈R',∀ i∈free,row i∈U' i := by
    obtain ⟨row,hrow,hrowS,hrowU⟩ := hprojection
    exact ⟨fun i => ⟨row i,hrowS i⟩,hrow,hrowU⟩
  obtain ⟨row,hrow,hrowS,hrowU⟩ := structural_strategy_propagation_positive
    wB (fun i => restrictedOperation_isSpecialWeakNearUnanimity _ (hv i)) hr T
    (by change 0 < n-k.val; omega) (S.relationAt_closed hR k.castSucc) free hTne hTsub U'
    hU' (by simpa only [hkind] using hnonlinear) hUne' hUsub' hprojection'
  refine ⟨fun i => (row i).val,hrow,?_,hrowU⟩
  intro i
  exact hrowS i

end ImpDichotomy.CSP.AlgebraicReductions

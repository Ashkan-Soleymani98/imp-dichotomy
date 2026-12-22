import ImpDichotomy.CSP.MixedLinearHistoryRealization
import ImpDichotomy.CSP.StructuralDomainChainExtensions
import ImpDichotomy.CSP.BlockwiseLinearMixing

/-!
# The full three-corner linear-feasibility argument in source 9.9

First 8.28 is applied to the actual boundary image and its inherited
history. Then the resulting initial-body row is propagated through every
old stage, using 8.26 at nonlinear steps and the actual projection-image
formula at linear steps. No terminal-body feasibility premise is used.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    [∀ i,Fintype (A i)] {r n : ℕ}

theorem mixed_history_three_corner_realization
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : StructuralDomainChain v n)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (hne : ∀ j,∃ row∈R,∀ i,row i∈S.domains j i)
    (hsub : ∀ j i,∀ a∈S.domains j i,
      ∃ row∈R,(∀ q,row q∈S.domains j q) ∧ row i=a)
    (free : Finset I) (U : ∀ i,Set (A i))
    (hU : UniformStructuralFamily .linear
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈U i}))
    (hUne : ∀ i,(U i).Nonempty) (hUsub : ∀ i,U i⊆S.domains (Fin.last n) i)
    (himages : ∀ k : Fin n,S.kinds k=.linear → ∀ i∉free,
      S.domains k.succ i=restrictedCoordinateImage R
        (fun q => if q∈free then S.domains k.succ q else S.domains k.castSucc q) i)
    (block : Finset free) (a b : ∀ i : free,A i.val)
    (ha : ∀ i,a i∈U i.val)
    (hba : splice (block : Set free) b a∈projectRelation R free)
    (hab : splice (block : Set free) a b∈projectRelation R free)
    (hbb : b∈projectRelation R free) :
    ∃ row∈R,(∀ i,row i∈S.domains (Fin.last n) i) ∧ ∀ i∈free,row i∈U i := by
  have hclosedU : ∀ i,IsSubuniverse (v i) (U i) := by
    intro i args hargs
    let args' : Fin r → S.domains (Fin.last n) i := fun q => ⟨args q,hUsub i (hargs q)⟩
    exact (hU i).1 args' hargs
  let C := S.extend .linear U hclosedU hUsub hU
  let T : StructuralDomainChain (fun i : free => v i.val) (n+1) := {
    domains := fun j i => C.domains j i.val
    closed := fun j i => C.closed j i.val
    initial := fun i => C.initial i.val
    kinds := C.kinds
    subset := fun j i => C.subset j i.val
    step := fun j => (C.step j).reindex Subtype.val }
  have hTsub : ∀ j : Fin (n+1),∀ i,∀ x∈T.domains j.castSucc i,
      ∃ row∈projectRelation R free,(∀ q,row q∈T.domains j.castSucc q) ∧ row i=x := by
    intro j i x hx
    have hx' : x∈S.domains j i.val := by
      simpa only [T,C,StructuralDomainChain.extend_domains_castSucc] using hx
    obtain ⟨row,hrow,hrowS,hrowi⟩ := hsub j i.val x hx'
    refine ⟨restrictTuple free row,⟨row,hrow,rfl⟩,?_,hrowi⟩
    intro q
    simpa only [T,C,StructuralDomainChain.extend_domains_castSucc,restrictTuple] using hrowS q.val
  have hprefix : ∃ row∈projectRelation R free,
      ∀ i,row i∈T.domains (Fin.last n).castSucc i := by
    obtain ⟨row,hrow,hrowS⟩ := hne (Fin.last n)
    refine ⟨restrictTuple free row,⟨row,hrow,rfl⟩,?_⟩
    intro i
    simpa only [T,C,StructuralDomainChain.extend_domains_castSucc,restrictTuple] using hrowS i.val
  obtain ⟨row,hrow,hrowU⟩ := blockwise_linear_mixing (fun i : free => v i.val)
    (fun i => hv i.val) hr T (by simp [T,C]) (projectRelation_closed v hR free)
    hTsub hprefix block a b (by simpa only [T,C,StructuralDomainChain.extend_domains_last] using ha)
    hba hab hbb
  have hprojection : ∃ row∈R,∀ i∈free,row i∈U i := by
    obtain ⟨body,hbody,hbodyrow⟩ := hrow
    refine ⟨body,hbody,?_⟩
    intro i hi
    have heq : body i=row ⟨i,hi⟩ := congrFun hbodyrow ⟨i,hi⟩
    rw [heq]
    simpa only [T,C,StructuralDomainChain.extend_domains_last] using hrowU ⟨i,hi⟩
  exact structural_history_linear_boundary_realization v hv hr S hR hne hsub free U hU hUne
    hUsub himages hprojection

end ImpDichotomy.CSP.AlgebraicReductions

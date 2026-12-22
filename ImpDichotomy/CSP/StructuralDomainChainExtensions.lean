import ImpDichotomy.CSP.StructuralPartialSolutionChains

/-! # Appending a structural domain step without a satisfiability premise -/

namespace ImpDichotomy.CSP.AlgebraicReductions.StructuralDomainChain

open Algebra ScopedInstance

variable {I : Type} {A : I → Type} {r n : ℕ} {v : ∀ i, (Fin r → A i) → A i}

private theorem step_congr (E F G H : ∀ i, Set (A i))
    (hE : ∀ i, IsSubuniverse (v i) (E i)) (hF : ∀ i, IsSubuniverse (v i) (F i))
    (kind : ReductionKind) (hEF : E=F) (hGH : G=H)
    (hstep : UniformStructuralFamily kind (fun i => restrictedOperation (hE i))
      (fun i => {a : E i | a.val∈G i})) :
    UniformStructuralFamily kind (fun i => restrictedOperation (hF i))
      (fun i => {a : F i | a.val∈H i}) := by
  cases hEF
  cases hGH
  exact hstep

def extend (S : StructuralDomainChain v n) (kind : ReductionKind)
    (B : ∀ i, Set (A i)) (hclosed : ∀ i, IsSubuniverse (v i) (B i))
    (hsub : ∀ i, B i⊆S.domains (Fin.last n) i)
    (hstep : UniformStructuralFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈B i})) : StructuralDomainChain v (n+1) where
  domains := Fin.lastCases B S.domains
  closed := by
    intro j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · simpa only [Fin.lastCases_last] using hclosed
    · simpa only [Fin.lastCases_castSucc] using S.closed q
  initial := by
    intro i
    change Fin.lastCases (motive := fun _ => ∀ i, Set (A i)) B S.domains
      (0 : Fin (n+1)).castSucc i=Set.univ
    rw [Fin.lastCases_castSucc]
    exact S.initial i
  kinds := Fin.lastCases kind S.kinds
  subset := by
    intro j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · simpa only [Fin.succ_last,Fin.lastCases_last,Fin.lastCases_castSucc] using hsub
    · simpa only [Fin.lastCases_castSucc,Fin.succ_castSucc] using S.subset q
  step := by
    intro j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · simp only [Fin.lastCases_last]
      apply step_congr (S.domains (Fin.last n)) _ B _ (S.closed (Fin.last n)) _ kind
        (by simp only [Fin.lastCases_castSucc]) ?_ hstep
      simp only [Fin.succ_last,Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
      apply step_congr (S.domains q.castSucc) _ (S.domains q.succ) _ (S.closed q.castSucc) _
        (S.kinds q) (by simp only [Fin.lastCases_castSucc]) ?_ (S.step q)
      simp only [Fin.succ_castSucc,Fin.lastCases_castSucc]

@[simp] theorem extend_domains_castSucc (S : StructuralDomainChain v n) (kind : ReductionKind)
    (B : ∀ i, Set (A i)) (hclosed : ∀ i, IsSubuniverse (v i) (B i))
    (hsub : ∀ i, B i⊆S.domains (Fin.last n) i)
    (hstep : UniformStructuralFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈B i})) (j : Fin (n+1)) :
    (S.extend kind B hclosed hsub hstep).domains j.castSucc=S.domains j := by
  simp [extend]

@[simp] theorem extend_domains_last (S : StructuralDomainChain v n) (kind : ReductionKind)
    (B : ∀ i, Set (A i)) (hclosed : ∀ i, IsSubuniverse (v i) (B i))
    (hsub : ∀ i, B i⊆S.domains (Fin.last n) i)
    (hstep : UniformStructuralFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈B i})) :
    (S.extend kind B hclosed hsub hstep).domains (Fin.last (n+1))=B := by
  simp [extend]

@[simp] theorem extend_kinds_last (S : StructuralDomainChain v n) (kind : ReductionKind)
    (B : ∀ i, Set (A i)) (hclosed : ∀ i, IsSubuniverse (v i) (B i))
    (hsub : ∀ i, B i⊆S.domains (Fin.last n) i)
    (hstep : UniformStructuralFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈B i})) :
    (S.extend kind B hclosed hsub hstep).kinds (Fin.last n)=kind := by
  simp [extend]

end ImpDichotomy.CSP.AlgebraicReductions.StructuralDomainChain

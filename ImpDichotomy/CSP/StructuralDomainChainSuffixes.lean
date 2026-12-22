import ImpDichotomy.CSP.StructuralStrategyPropagation
import ImpDichotomy.CSP.StructuralFamilyPullbacks

/-! # Actual suffixes of structural histories in their current carriers -/

namespace ImpDichotomy.CSP.AlgebraicReductions.StructuralDomainChain

open Algebra ScopedInstance Relations

variable {I : Type} {A : I → Type} [∀ i,Finite (A i)] {r n : ℕ}
    {v : ∀ i,(Fin r → A i) → A i} (S : StructuralDomainChain v n)

def offset (k : ℕ) (hk : k ≤ n) (j : Fin (n-k+1)) : Fin (n+1) :=
  ⟨k+j.val,by have := j.isLt; omega⟩

def suffixDomains (k : ℕ) (hk : k ≤ n) (j : Fin (n-k+1)) (i : I) :
    Set (S.domains ⟨k,by omega⟩ i) :=
  {a | a.val∈S.domains (offset k hk j) i}

theorem suffixDomains_closed (k : ℕ) (hk : k ≤ n) (j : Fin (n-k+1)) (i : I) :
    IsSubuniverse (restrictedOperation (S.closed ⟨k,by omega⟩ i)) (S.suffixDomains k hk j i) := by
  intro args hargs
  exact S.closed (offset k hk j) i (fun q => (args q).val) hargs

def suffixStageHom (k : ℕ) (hk : k ≤ n) (j : Fin (n-k+1)) (i : I) :
    OperationHom (restrictedOperation (S.suffixDomains_closed k hk j i))
      (restrictedOperation (S.closed (offset k hk j) i)) :=
  { toFun := fun a => ⟨a.val.val,a.property⟩
    map_operation := fun _ => Subtype.ext rfl }

theorem suffixStageHom_surjective (k : ℕ) (hk : k ≤ n) (j : Fin (n-k+1)) (i : I) :
    Function.Surjective (S.suffixStageHom k hk j i) := by
  intro a
  have hle : (⟨k,by omega⟩ : Fin (n+1)) ≤ offset k hk j := by
    change k ≤ k+j.val
    omega
  exact ⟨⟨⟨a.val,S.domains_antitone _ _ hle i a.property⟩,a.property⟩,Subtype.ext rfl⟩

def suffix (hv : ∀ i,IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    (k : ℕ) (hk : k ≤ n) :
    StructuralDomainChain (fun i => restrictedOperation (S.closed ⟨k,by omega⟩ i)) (n-k) where
  domains := S.suffixDomains k hk
  closed := S.suffixDomains_closed k hk
  initial := by
    intro i
    apply Set.eq_univ_of_forall
    intro a
    change a.val∈S.domains (offset k hk 0) i
    have heq : offset k hk 0=(⟨k,by omega⟩ : Fin (n+1)) := Fin.ext (Nat.add_zero k)
    rw [heq]
    exact a.property
  kinds := fun j => S.kinds ⟨k+j.val,by have := j.isLt; omega⟩
  subset := by
    intro j i a ha
    exact S.subset ⟨k+j.val,by have := j.isLt; omega⟩ i ha
  step := by
    intro j
    let q : Fin n := ⟨k+j.val,by have := j.isLt; omega⟩
    have hw (i : I) : IsSpecialWeakNearUnanimity
        (restrictedOperation (S.suffixDomains_closed k hk j.castSucc i)) :=
      restrictedOperation_isSpecialWeakNearUnanimity _
        (restrictedOperation_isSpecialWeakNearUnanimity _ (hv i))
    exact UniformStructuralFamily.pullback _ _ hw hr (S.suffixStageHom k hk j.castSucc)
      (S.suffixStageHom_surjective k hk j.castSucc) _ (S.step q)

@[simp] theorem suffix_domains (hv : ∀ i,IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    (k : ℕ) (hk : k ≤ n) (j : Fin (n-k+1)) (i : I) :
    (S.suffix hv hr k hk).domains j i=S.suffixDomains k hk j i := rfl

@[simp] theorem suffix_kinds (hv : ∀ i,IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    (k : ℕ) (hk : k ≤ n) (j : Fin (n-k)) :
    (S.suffix hv hr k hk).kinds j=S.kinds ⟨k+j.val,by have := j.isLt; omega⟩ := rfl

def relationAt (R : Set (∀ i,A i)) (k : Fin (n+1)) : Set (∀ i,S.domains k i) :=
  {row | (fun i => (row i).val)∈R}

theorem relationAt_closed {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (k : Fin (n+1)) :
    IsSubuniverse (productOperation (fun i => restrictedOperation (S.closed k i)))
      (S.relationAt R k) := by
  intro rows hrows
  exact hR (fun j i => (rows j i).val) hrows

end ImpDichotomy.CSP.AlgebraicReductions.StructuralDomainChain

import ImpDichotomy.Complexity.LinearQuotientAlgebra
import ImpDichotomy.CSP.IrreducibilityBounds
import ImpDichotomy.CSP.IrreducibilityRecursiveInputs

/-! # Literal linear-kernel class fibres for the smaller-instance recursion

A quotient assignment determines one actual finite subset of each declared
current domain. Other ambient slots retain their original domains. A fibre
has a solution exactly when the original instance has a solution with those
quotient classes; no lifting of arbitrary quotient solutions is asserted.
-/

namespace ImpDichotomy.Complexity.LinearFibre

open Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

theorem exists_class_representative (w : (Fin m → D) → D) (S C : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hC : C∈LinearKernelCodeMachine.quotientDomain w S) :
    ∃ a : ↥(S : Set D),LinearKernelCodeMachine.block w S a.val=C := by
  rw [LinearKernelCodeMachine.quotientDomain_closed w S hS] at hC
  obtain ⟨a,ha⟩:=((linearKernel (restrictedOperation hS)).mem_classCodes (LinearKernelCodeMachine.embedding S) C).mp hC
  exact ⟨a,(LinearKernelCodeMachine.block_closed w S hS a).trans ha⟩

theorem class_subset (w : (Fin m → D) → D) (S C : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hC : C∈LinearKernelCodeMachine.quotientDomain w S) : C⊆S := by
  obtain ⟨a,ha⟩:=exists_class_representative w S C hS hC
  rw [←ha,LinearKernelCodeMachine.block_closed w S hS]
  intro b hb
  obtain ⟨z,hz,he⟩:=((linearKernel (restrictedOperation hS)).mem_classCode (LinearKernelCodeMachine.embedding S) a b).mp hb
  exact he ▸ z.property

theorem class_nonempty (w : (Fin m → D) → D) (S C : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hC : C∈LinearKernelCodeMachine.quotientDomain w S) : C.Nonempty := by
  obtain ⟨a,ha⟩:=exists_class_representative w S C hS hC
  rw [←ha]
  exact LinearKernelCodeMachine.block_nonempty w S hS a

theorem mem_class_iff (w : (Fin m → D) → D) (S C : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hC : C∈LinearKernelCodeMachine.quotientDomain w S) (a : D) :
    a∈C ↔ a∈S ∧ LinearKernelCodeMachine.block w S a=C := by
  constructor
  · intro ha
    have haS:=class_subset w S C hS hC ha
    obtain ⟨b,hb⟩:=exists_class_representative w S C hS hC
    have hab : (linearKernel (restrictedOperation hS)).setoid.r b ⟨a,haS⟩ := by
      apply ((linearKernel (restrictedOperation hS)).embedding_mem_classCode (LinearKernelCodeMachine.embedding S) b ⟨a,haS⟩).mp
      simpa only [←hb,LinearKernelCodeMachine.block_closed w S hS] using ha
    exact ⟨haS,((LinearKernelCodeMachine.block_eq_iff w S hS ⟨a,haS⟩ b).mpr
      ((linearKernel (restrictedOperation hS)).setoid.symm hab)).trans hb⟩
  · rintro ⟨ha,he⟩
    rw [←he,LinearKernelCodeMachine.block_closed w S hS ⟨a,ha⟩]
    exact ((linearKernel (restrictedOperation hS)).embedding_mem_classCode (LinearKernelCodeMachine.embedding S)
      ⟨a,ha⟩ ⟨a,ha⟩).mpr ((linearKernel (restrictedOperation hS)).setoid.refl _)

theorem class_closed (w : (Fin m → D) → D) (hw : IsIdempotent w) (S C : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hC : C∈LinearKernelCodeMachine.quotientDomain w S) :
    IsSubuniverse w (C : Set D) := by
  obtain ⟨a,ha⟩:=exists_class_representative w S C hS hC
  let c:=linearKernel (restrictedOperation hS)
  intro values hvalues
  have hsub:=class_subset w S C hS hC
  let lifted : Fin m → ↥(S : Set D) := fun i => ⟨values i,hsub (hvalues i)⟩
  have hrel (i : Fin m) : c.setoid.r a (lifted i) := by
    apply (c.embedding_mem_classCode (LinearKernelCodeMachine.embedding S) a (lifted i)).mp
    simpa only [←ha,LinearKernelCodeMachine.block_closed w S hS] using hvalues i
  have ho:=congruence_class_closed (restrictedOperation_idempotent hS hw) c a lifted hrel
  rw [←ha,LinearKernelCodeMachine.block_closed w S hS]
  exact (c.embedding_mem_classCode (LinearKernelCodeMachine.embedding S) a (restrictedOperation hS lifted)).mpr ho

theorem class_card_lt (w : (Fin m → D) → D) (S C : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hC : C∈LinearKernelCodeMachine.quotientDomain w S)
    (hproper : linearKernel (restrictedOperation hS)≠⊤) : C.card< S.card := by
  have hsub:=class_subset w S C hS hC
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub,?_⟩
  intro he
  obtain ⟨a,ha⟩:=exists_class_representative w S C hS hC
  let c:=linearKernel (restrictedOperation hS)
  apply hproper
  apply (OperationCongruence.eq_top_iff c).mpr
  have hfull (b : ↥(S : Set D)) : c.setoid.r a b := by
    apply (c.embedding_mem_classCode (LinearKernelCodeMachine.embedding S) a b).mp
    rw [←LinearKernelCodeMachine.block_closed w S hS a,ha,he]
    exact b.property
  intro b d
  exact c.setoid.trans (c.setoid.symm (hfull b)) (hfull d)

def ValidAssignment (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (φ : P.vars → Finset D) : Prop := ∀ x,φ x∈LinearKernelCodeMachine.quotientDomain w (P.domains x.val)

def domains (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) : CSP.Domains (Fin n) D :=
  fun x => if hx : x∈P.vars then φ ⟨x,hx⟩ else P.domains x

def fibreInstance (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) : CSP.ScopedInstance (Fin n) D :=
  P.withDomains (domains P φ)

@[simp] theorem domains_declared (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) (x : P.vars) :
    domains P φ x.val=φ x := by simp only [domains,dif_pos x.property]

@[simp] theorem domains_inactive (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D)
    (x : Fin n) (hx : x∉P.vars) : domains P φ x=P.domains x := by simp only [domains,dif_neg hx]

theorem domains_subset (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (φ : P.vars → Finset D) (hφ : ValidAssignment w P φ) :
    ∀ x,domains P φ x⊆P.domains x := by
  intro x
  by_cases hx : x∈P.vars
  · rw [domains,dif_pos hx]
    exact class_subset w _ _ (hclosed x) (hφ ⟨x,hx⟩)
  · rw [domains_inactive P φ x hx]

theorem domains_closed (w : (Fin m → D) → D) (hw : IsIdempotent w) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (φ : P.vars → Finset D) (hφ : ValidAssignment w P φ) :
    ∀ x,IsSubuniverse w (domains P φ x : Set D) := by
  intro x
  by_cases hx : x∈P.vars
  · rw [domains,dif_pos hx]
    exact class_closed w hw _ _ (hclosed x) (hφ ⟨x,hx⟩)
  · rw [domains_inactive P φ x hx]
    exact hclosed x

theorem solution_iff (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (φ : P.vars → Finset D) (hφ : ValidAssignment w P φ)
    (ψ : P.vars → D) : ψ∈(fibreInstance P φ).Solutions ↔ ψ∈P.Solutions ∧
      ∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=φ x := by
  constructor
  · intro hψ
    have hsource:=P.withDomains_solution _ (domains_subset w P hclosed φ hφ) hψ
    refine ⟨hsource,?_⟩
    intro x
    have hx:=hψ.1 x
    change ψ x∈domains P φ x.val at hx
    rw [domains_declared] at hx
    exact ((mem_class_iff w _ _ (hclosed x.val) (hφ x) _).mp hx).2
  · rintro ⟨hψ,hcodes⟩
    refine ⟨?_,hψ.2⟩
    intro x
    change ψ x∈domains P φ x.val
    rw [domains_declared]
    exact (mem_class_iff w _ _ (hclosed x.val) (hφ x) _).mpr ⟨hψ.1 x,hcodes x⟩

theorem maxDomainSize_lt (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (φ : P.vars → Finset D) (hφ : ValidAssignment w P φ)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card → linearKernel (restrictedOperation (hclosed x))≠⊤) :
    (fibreInstance P φ).maxDomainSize< P.maxDomainSize := by
  apply (Finset.sup_lt_iff (by omega : 0< P.maxDomainSize)).mpr
  intro x hx
  change x∈P.vars at hx
  change (domains P φ x).card< P.maxDomainSize
  rw [domains,dif_pos hx]
  by_cases hlarge : 1<(P.domains x).card
  · exact (class_card_lt w _ _ (hclosed x) (hφ ⟨x,hx⟩) (hproper x hx hlarge)).trans_le
      (Finset.le_sup (f := fun x => (P.domains x).card) hx)
  · have hle:=(Finset.card_le_card (class_subset w _ _ (hclosed x) (hφ ⟨x,hx⟩)))
    omega

theorem boundedArity (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) {R : ℕ}
    (hbound : P.BoundedArity R) : (fibreInstance P φ).BoundedArity R := hbound

end ImpDichotomy.Complexity.LinearFibre

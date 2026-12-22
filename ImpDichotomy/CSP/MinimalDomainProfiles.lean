import ImpDichotomy.CSP.DomainProfileOrder
import ImpDichotomy.CSP.StructuralTransport
import ImpDichotomy.Algebra.WNUTransport

/-!
# Actual minimal one-of-four steps strictly lower the domain profile

Equal old finite domains have identical restricted algebras.  An actual
surjective homomorphism transports structural candidates between their
two occurrences, so minimality prevents one occurrence staying unchanged
while another shrinks.  The absorbing branch retains the source's fixed
common binary term.  The resulting profile decrease survives arbitrarily
many copied variables and gives the concrete smaller-domain inequality
needed by the simultaneous source9 induction.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X Y D : Type} [DecidableEq X] [DecidableEq D] [Fintype D]
    {r : ℕ} {w : (Fin r → D) → D}

def ClosedDomains.sameDomainHom (A : ClosedDomains (X := X) w) (x y : X)
    (h : A.domains x = A.domains y) : OperationHom (A.operation x) (A.operation y) where
  toFun := fun a => ⟨a.val, by rw [← h]; exact a.property⟩
  map_operation := by intro a; apply Subtype.ext; rfl

omit [DecidableEq X] [DecidableEq D] [Fintype D] in
theorem ClosedDomains.sameDomainHom_surjective (A : ClosedDomains (X := X) w) (x y : X)
    (h : A.domains x = A.domains y) : Function.Surjective (A.sameDomainHom x y h) := by
  intro b
  refine ⟨⟨b.val, ?_⟩, ?_⟩
  · rw [h]
    exact b.property
  · apply Subtype.ext
    rfl

omit [DecidableEq X] [DecidableEq D] in
private theorem minimal_structural_uniform
    (vars : Finset X) (A B : ClosedDomains (X := X) w) (kind : ReductionKind)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hsub : ∀ x ∈ vars, B.domains x ⊆ A.domains x)
    (hmin : ∀ x ∈ vars, IsMinimalNonemptySubuniverseOf
      (HasStructuralType kind (A.operation x)) (A.relative B x)) :
    ∀ x ∈ vars, ∀ y ∈ vars, A.domains x = A.domains y →
      B.domains x ≠ A.domains x → B.domains y ≠ A.domains y := by
  intro x hx y hy hA hxne hyEq
  let f := A.sameDomainHom y x hA.symm
  have hf : Function.Surjective f := A.sameDomainHom_surjective y x hA.symm
  let C : Set (A.domains y : Set D) := f ⁻¹' (A.relative B x)
  have hCne : C.Nonempty := by
    obtain ⟨a, ha⟩ := (hmin x hx).1
    obtain ⟨b, hb⟩ := hf a
    refine ⟨b, ?_⟩
    change f b ∈ A.relative B x
    rw [hb]
    exact ha
  have hCsub : C ⊆ A.relative B y := by
    intro a _
    change a.val ∈ B.domains y
    rw [hyEq]
    exact a.property
  have hCtype : HasStructuralType kind (A.operation y) C :=
    HasStructuralType.preimage_of_surjective f hf
      (restrictedOperation_isSpecialWeakNearUnanimity (A.closed y) hw) hr (hmin x hx).2.1
  have hCeq : C = A.relative B y := (hmin y hy).2.2 C hCne hCsub hCtype
  apply hxne
  apply Finset.Subset.antisymm (hsub x hx)
  intro a ha
  let b : (A.domains y : Set D) := ⟨a, by rw [← hA]; exact ha⟩
  have hb : b ∈ A.relative B y := by
    change a ∈ B.domains y
    rw [hyEq]
    exact b.property
  have hbin : b ∈ C := hCeq.symm ▸ hb
  exact hbin

omit [DecidableEq X] [DecidableEq D] [Fintype D] in
private theorem minimal_binary_uniform
    (vars : Finset X) (A B : ClosedDomains (X := X) w) (term : AlgebraTerm r (Fin 2))
    (hmin : ∀ x ∈ vars, IsMinimalBinaryWith w (A.domains x) (B.domains x) term) :
    ∀ x ∈ vars, ∀ y ∈ vars, A.domains x = A.domains y →
      B.domains x ≠ A.domains x → B.domains y ≠ A.domains y := by
  intro x hx y hy hA hxne hyEq
  have hsub : B.domains x ⊆ B.domains y := by
    rw [hyEq, ← hA]
    exact (hmin x hx).2.1
  have hterm : AbsorbsWith w (A.domains y : Set D) (B.domains x : Set D) term := by
    rw [← hA]
    exact (hmin x hx).2.2.2.1
  have heq : B.domains x = B.domains y := (hmin y hy).2.2.2.2 (B.domains x)
    (hmin x hx).1 hsub (hmin x hx).2.2.1 hterm
  exact hxne (heq.trans (hyEq.trans hA.symm))

omit [DecidableEq X] [DecidableEq D] in
theorem IsMinimalReductionOfType.uniform_shrinking
    {P : ScopedInstance X D} {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) :
    ∀ x ∈ P.vars, ∀ y ∈ P.vars, A.domains x = A.domains y →
      B.domains x ≠ A.domains x → B.domains y ≠ A.domains y := by
  cases kind with
  | absorbing =>
      obtain ⟨term, ht⟩ := hmin.2
      exact minimal_binary_uniform P.vars A B term ht
  | central =>
      exact minimal_structural_uniform P.vars A B .central hw hr
        (fun x _ => hmin.1.1 x) hmin.2
  | pc =>
      exact minimal_structural_uniform P.vars A B .pc hw hr
        (fun x _ => hmin.1.1 x) hmin.2
  | linear =>
      exact minimal_structural_uniform P.vars A B .linear hw hr
        (fun x _ => hmin.1.1 x) hmin.2

theorem IsMinimalReductionOfType.domainRank_lt
    {P : ScopedInstance X D} {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (hmin : IsMinimalReductionOfType P kind A B) (hproper : IsProperReduction P A B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) :
    DomainProfile.domainRank P.vars B.domains < DomainProfile.domainRank P.vars A.domains :=
  DomainProfile.domainRank_lt_of_uniform_shrinking P.vars A.domains B.domains
    (fun x _ => hmin.1.1 x) hproper (hmin.uniform_shrinking hw hr)

theorem IsMinimalReductionOfType.copied_domainRank_lt [DecidableEq Y]
    {P : ScopedInstance X D} {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (hmin : IsMinimalReductionOfType P kind A B) (hproper : IsProperReduction P A B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (copies : Finset Y) (parent : Y → X) (hparent : ∀ y ∈ copies, parent y ∈ P.vars) :
    DomainProfile.domainRank copies (B.domains ∘ parent) < DomainProfile.domainRank P.vars A.domains :=
  (DomainProfile.domainRank_reindex_le P.vars copies parent B.domains hparent).trans_lt
    (hmin.domainRank_lt hproper hw hr)

namespace ReductionStrategy

variable {P : ScopedInstance X D}

def profileRank (S : ReductionStrategy P w) (i : Fin (S.length + 1)) : ℕ :=
  DomainProfile.domainRank P.vars (S.stages i).domains

theorem profileRank_step_lt (S : ReductionStrategy P w) (hmin : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin S.length) :
    S.profileRank i.succ < S.profileRank i.castSucc :=
  (hmin i).domainRank_lt (S.proper i) hw hr

end ReductionStrategy
end ImpDichotomy.CSP.ScopedInstance

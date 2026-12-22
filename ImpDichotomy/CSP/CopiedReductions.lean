import ImpDichotomy.CSP.ReductionStrategy

/-!
# Literal one-of-four certificates on copied domain families

The actual finite domains are composed with the parent map. Absorbing
reductions keep the same syntactic binary term; all other certificates
refer to the definitionally identical parent restricted operation.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X Y D : Type} {r : ℕ} {w : (Fin r → D) → D}

def ClosedDomains.copy (A : ClosedDomains (X := X) w) (parent : Y → X) :
    ClosedDomains (X := Y) w where
  domains := A.domains ∘ parent
  closed := fun y => A.closed (parent y)

theorem HasReductionType.copy {P : ScopedInstance X D} {Q : ScopedInstance Y D}
    {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (h : HasReductionType P kind A B) (parent : Y → X)
    (hparent : ∀ y ∈ Q.vars, parent y ∈ P.vars) :
    HasReductionType Q kind (A.copy parent) (B.copy parent) := by
  refine ⟨fun y => h.1 (parent y), ?_⟩
  cases kind with
  | absorbing =>
      obtain ⟨term, hterm⟩ := h.2
      exact ⟨term, fun y hy => hterm (parent y) (hparent y hy)⟩
  | central => exact fun y hy => h.2 (parent y) (hparent y hy)
  | pc => exact fun y hy => h.2 (parent y) (hparent y hy)
  | linear => exact fun y hy => h.2 (parent y) (hparent y hy)

theorem IsMinimalReductionOfType.copy {P : ScopedInstance X D} {Q : ScopedInstance Y D}
    {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (h : IsMinimalReductionOfType P kind A B) (parent : Y → X)
    (hparent : ∀ y ∈ Q.vars, parent y ∈ P.vars) :
    IsMinimalReductionOfType Q kind (A.copy parent) (B.copy parent) := by
  refine ⟨h.1.copy parent hparent, ?_⟩
  cases kind with
  | absorbing =>
      obtain ⟨term, hterm⟩ := h.2
      exact ⟨term, fun y hy => hterm (parent y) (hparent y hy)⟩
  | central => exact fun y hy => h.2 (parent y) (hparent y hy)
  | pc => exact fun y hy => h.2 (parent y) (hparent y hy)
  | linear => exact fun y hy => h.2 (parent y) (hparent y hy)

theorem IsProperReduction.copy_of_parent_surjective {P : ScopedInstance X D} {Q : ScopedInstance Y D}
    {A B : ClosedDomains (X := X) w} (h : IsProperReduction P A B) (parent : Y → X)
    (honto : ∀ x ∈ P.vars, ∃ y ∈ Q.vars, parent y = x) :
    IsProperReduction Q (A.copy parent) (B.copy parent) := by
  obtain ⟨x, hx, hproper⟩ := h
  obtain ⟨y, hy, rfl⟩ := honto x hx
  exact ⟨y, hy, hproper⟩

end ImpDichotomy.CSP.ScopedInstance

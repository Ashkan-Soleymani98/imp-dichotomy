import ImpDichotomy.Algebra.FiniteClones

/-! # Actual clones of language polymorphisms and idempotent polymorphisms -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

def languagePolymorphisms (Γ : Language D) : OperationClone D where
  operations := fun _ t => Preserves Γ t
  projections := fun _ i => preserves_projection i
  composition := fun _ _ _ _ hf hg => preserves_compose hf hg

def idempotentPolymorphisms (Γ : Language D) : OperationClone D where
  operations := fun _ t => Preserves Γ t ∧ IsIdempotent t
  projections := fun _ i => ⟨preserves_projection i, isIdempotent_projection i⟩
  composition := fun _ _ _ _ hf hg =>
    ⟨preserves_compose hf.1 (fun i => (hg i).1),
      isIdempotent_compose hf.2 (fun i => (hg i).2)⟩

theorem idempotentPolymorphisms_le (Γ : Language D) :
    idempotentPolymorphisms Γ ≤ languagePolymorphisms Γ := fun _ _ hf => hf.1

theorem hasTaylor_iff_idempotentClone (Γ : Language D) :
    HasTaylor Γ ↔ ∃ n, 0 < n ∧ ∃ t : (Fin n → D) → D,
      t ∈ (idempotentPolymorphisms Γ).operations n ∧ IsTaylor t := by
  constructor
  · rintro ⟨n, hn, t, hpres, hTaylor⟩
    exact ⟨n, hn, t, ⟨hpres, hTaylor.1⟩, hTaylor⟩
  · rintro ⟨n, hn, t, hmem, hTaylor⟩
    exact ⟨n, hn, t, hmem.1, hTaylor⟩

end ImpDichotomy.Algebra.OperationClone

import ImpDichotomy.Reduction.Core

/-!
# Polymorphisms of singleton expansions

Preserving the added singleton tables is exactly fixing the corresponding
constant inputs. Since Taylor operations are idempotent, adding any finite
collection of singleton names preserves existence of a Taylor polymorphism.
-/

namespace ImpDichotomy.Reduction

variable {D I : Type}

theorem preserves_indexedLanguage_iff [Fintype I] (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D)) {k : ℕ}
    (t : (Fin k → D) → D) :
    Preserves (indexedLanguage arity table) t ↔
      ∀ (i : I) (a : Fin k → Fin (arity i) → D),
        (∀ j, a j ∈ table i) → (fun l => t (fun j => a j l)) ∈ table i := by
  let P : I → Prop := fun i =>
    ∀ a : Fin k → Fin (arity i) → D,
      (∀ j, a j ∈ table i) → (fun l => t (fun j => a j l)) ∈ table i
  constructor
  · intro h i
    have hi : P ((Fintype.equivFin I).symm ((Fintype.equivFin I) i)) :=
      h ((Fintype.equivFin I) i)
    rw [Equiv.symm_apply_apply] at hi
    exact hi
  · intro h j
    exact h ((Fintype.equivFin I).symm j)

theorem preserves_partialSingletonExpansion_iff (Γ : Language D) (B : Finset D)
    {k : ℕ} (t : (Fin k → D) → D) :
    Preserves (partialSingletonExpansion Γ B) t ↔
      Preserves Γ t ∧ ∀ b ∈ B, t (fun _ => b) = b := by
  classical
  rw [partialSingletonExpansion, preserves_indexedLanguage_iff]
  constructor
  · intro h
    constructor
    · intro r
      exact h (Sum.inl r)
    · intro b hb
      have hmem := h (Sum.inr (⟨b, hb⟩ : B)) (fun _ _ => b)
        (fun _ => Finset.mem_singleton.mpr rfl)
      have heq : (fun _ : Fin 1 => t (fun _ => b)) = (fun _ : Fin 1 => b) :=
        Finset.mem_singleton.mp hmem
      exact congrFun heq 0
  · rintro ⟨hΓ, hfix⟩ i
    cases i with
    | inl r => exact hΓ r
    | inr b =>
      intro a ha
      have hrows (j : Fin k) : a j = (fun _ : Fin 1 => b.val) :=
        Finset.mem_singleton.mp (ha j)
      apply Finset.mem_singleton.mpr
      funext l
      change t (fun j => a j l) = b.val
      rw [show (fun j => a j l) = (fun _ => b.val) from funext (fun j => congrFun (hrows j) l)]
      exact hfix b.val b.property

@[simp]
theorem hasTaylor_partialSingletonExpansion_iff (Γ : Language D) (B : Finset D) :
    HasTaylor (partialSingletonExpansion Γ B) ↔ HasTaylor Γ := by
  constructor
  · rintro ⟨k, hk, t, hpres, hTaylor⟩
    exact ⟨k, hk, t, ((preserves_partialSingletonExpansion_iff Γ B t).mp hpres).1, hTaylor⟩
  · rintro ⟨k, hk, t, hpres, hTaylor⟩
    exact ⟨k, hk, t, (preserves_partialSingletonExpansion_iff Γ B t).mpr
      ⟨hpres, fun b _ => hTaylor.1 b⟩, hTaylor⟩

variable [Fintype D]

theorem preserves_fullSingletonExpansion_iff (Γ : Language D) {k : ℕ}
    (t : (Fin k → D) → D) :
    Preserves (partialSingletonExpansion Γ Finset.univ) t ↔
      Preserves Γ t ∧ IsIdempotent t := by
  rw [preserves_partialSingletonExpansion_iff]
  simp only [Finset.mem_univ, forall_const, IsIdempotent]

theorem hasTaylor_fullSingletonExpansion_iff (Γ : Language D) :
    HasTaylor (partialSingletonExpansion Γ Finset.univ) ↔ HasTaylor Γ :=
  hasTaylor_partialSingletonExpansion_iff Γ Finset.univ

end ImpDichotomy.Reduction

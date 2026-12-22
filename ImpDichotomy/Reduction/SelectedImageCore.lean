import ImpDichotomy.Algorithm.NumberedConstants
import ImpDichotomy.Algebra.SingletonExpansion

/-!
# The selected-image singleton source has a non-Taylor induced core

A core retraction of the explicitly numbered partial singleton language fixes
all named values. If they cover the image of the noncovered endomorphism,
its core cannot have a Taylor operation: forgetting singleton names would
otherwise give a Taylor cover of that image. This is the structural part
of the restricted-pin hard-source argument, without an NP-hardness axiom.
-/

namespace ImpDichotomy.Reduction.SelectedImageCore

open Algorithm.NumberedConstants

variable {D : Type}

theorem preserves_unary_iff (Γ : Language D) (f : D → D) :
    Preserves Γ (fun a : Fin 1 → D => f (a 0)) ↔ IsEndomorphism Γ f := by
  constructor
  · intro h r a ha
    exact h r (fun _ => a) (fun _ => ha)
  · intro h r a ha
    exact h r (a 0) (ha 0)

theorem endomorphism_language_iff {b : ℕ} (Γ : Language D) (values : Fin b → D) (f : D → D) :
    IsEndomorphism (language Γ values) f ↔ IsEndomorphism Γ f ∧ ∀ i, f (values i) = values i := by
  rw [← preserves_unary_iff, preserves_language_iff, preserves_unary_iff]

theorem preserves_original_induced [Fintype D] {b r : ℕ}
    (Γ : Language D) (values : Fin b → D) (A : Finset D) (t : (Fin r → A) → A)
    (h : Preserves ((language Γ values).induced A) t) : Preserves (Γ.induced A) t := by
  classical
  let tables : (i : Fin Γ.relationCount ⊕ Fin b) → Finset (Fin (familyArity Γ i) → A) :=
    fun i => Finset.univ.filter (fun a => (fun j => (a j).val) ∈ familyTable Γ values i)
  change Preserves (Algorithm.NumberedSingletons.numberedLanguage finSumFinEquiv (familyArity Γ) tables) t at h
  have hi := (Algorithm.NumberedSingletons.preserves_numberedLanguage_iff finSumFinEquiv
    (familyArity Γ) tables t).mp h
  intro i
  exact hi (Sum.inl i)

theorem hasTaylor_original_induced [Fintype D] {b : ℕ}
    (Γ : Language D) (values : Fin b → D) (A : Finset D)
    (h : HasTaylor ((language Γ values).induced A)) : HasTaylor (Γ.induced A) := by
  obtain ⟨r, hr, t, hp, ht⟩ := h
  exact ⟨r, hr, t, preserves_original_induced Γ values A t hp, ht⟩

theorem exists_nonTaylor_core [Fintype D] [Nonempty D] {b : ℕ}
    (Γ : Language D) (values : Fin b → D) (e : endomorphisms Γ)
    (hne : ¬Covered Γ e) (hcover : Set.range e.val ⊆ Set.range values) :
    ∃ (A : Finset D) (r : endomorphisms (language Γ values)),
      A.Nonempty ∧ (∀ a : D, r.val a ∈ A) ∧ (∀ a ∈ A, r.val a = a) ∧
      (∀ i, values i ∈ A) ∧ IsCore ((language Γ values).induced A) ∧
      ¬HasTaylor ((language Γ values).induced A) := by
  classical
  obtain ⟨A, hA, r, hrange, hrfix, hcore⟩ := exists_core_retraction (language Γ values)
  have hfixed := ((endomorphism_language_iff Γ values r.val).mp r.property).2
  have hvalues : ∀ i, values i ∈ A := by
    intro i
    rw [← hfixed i]
    exact hrange _
  refine ⟨A, r, hA, hrange, hrfix, hvalues, hcore, ?_⟩
  intro ht
  apply hne
  refine ⟨A, ⟨hA, hasTaylor_original_induced Γ values A ht⟩, ?_⟩
  intro a
  obtain ⟨i, hi⟩ := hcover ⟨a, rfl⟩
  exact hi ▸ hvalues i

end ImpDichotomy.Reduction.SelectedImageCore

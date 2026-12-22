import ImpDichotomy.Reduction.Core

/-!
# Taylor operations on the full induced domain

Changing between a finite domain and its full-domain subtype preserves Taylor
polymorphisms. Thus the identity is covered exactly for Taylor languages, and
an injective covered endomorphism of a finite domain forces the whole language
to be Taylor.
-/

namespace ImpDichotomy

variable {D E : Type}

/-- Conjugate a finite-arity operation by a carrier equivalence. -/
def transportOperation {k : ℕ} (e : D ≃ E) (t : (Fin k → D) → D) :
    (Fin k → E) → E :=
  fun a => e (t (fun i => e.symm (a i)))

theorem isIdempotent_transportOperation {k : ℕ} (e : D ≃ E)
    {t : (Fin k → D) → D} (ht : IsIdempotent t) :
    IsIdempotent (transportOperation e t) := by
  intro a
  change e (t (fun _ => e.symm a)) = a
  rw [ht, e.apply_symm_apply]

theorem isTaylor_transportOperation {k : ℕ} (e : D ≃ E)
    {t : (Fin k → D) → D} (ht : IsTaylor t) :
    IsTaylor (transportOperation e t) := by
  refine ⟨isIdempotent_transportOperation e ht.1, ?_⟩
  intro i
  obtain ⟨u, v, hu, hv, huv⟩ := ht.2 i
  refine ⟨u, v, hu, hv, ?_⟩
  intro x y
  change e (t (fun j => e.symm (if u j then y else x))) =
    e (t (fun j => e.symm (if v j then y else x)))
  simp only [apply_ite]
  exact congrArg e (huv (e.symm x) (e.symm y))

section FiniteDomain

variable [Fintype D]

noncomputable def univDomainEquiv : D ≃ (Finset.univ : Finset D) := by
  classical
  exact {
    toFun := fun a => ⟨a, Finset.mem_univ a⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem preserves_transport_to_induced_univ (Γ : Language D) {k : ℕ}
    {t : (Fin k → D) → D} (ht : Preserves Γ t) :
    Preserves (Γ.induced Finset.univ) (transportOperation univDomainEquiv t) := by
  classical
  intro r a ha
  apply (Reduction.mem_induced_table Γ Finset.univ r _).mpr
  exact ht r (fun j i => (a j i).val)
    (fun j => (Reduction.mem_induced_table Γ Finset.univ r (a j)).mp (ha j))

theorem preserves_transport_from_induced_univ (Γ : Language D) {k : ℕ}
    {t : (Fin k → (Finset.univ : Finset D)) → (Finset.univ : Finset D)}
    (ht : Preserves (Γ.induced Finset.univ) t) :
    Preserves Γ (transportOperation univDomainEquiv.symm t) := by
  classical
  intro r a ha
  let e : D ≃ (Finset.univ : Finset D) := univDomainEquiv
  have hallowed (j : Fin k) : (fun i => e (a j i)) ∈ (Γ.induced Finset.univ).table r :=
    (Reduction.mem_induced_table Γ Finset.univ r _).mpr (ha j)
  exact (Reduction.mem_induced_table Γ Finset.univ r _).mp
    (ht r (fun j i => e (a j i)) hallowed)

@[simp]
theorem hasTaylor_induced_univ_iff (Γ : Language D) :
    HasTaylor (Γ.induced Finset.univ) ↔ HasTaylor Γ := by
  constructor
  · rintro ⟨k, hk, t, hpres, hTaylor⟩
    exact ⟨k, hk, transportOperation univDomainEquiv.symm t,
      preserves_transport_from_induced_univ Γ hpres,
      isTaylor_transportOperation univDomainEquiv.symm hTaylor⟩
  · rintro ⟨k, hk, t, hpres, hTaylor⟩
    exact ⟨k, hk, transportOperation univDomainEquiv t,
      preserves_transport_to_induced_univ Γ hpres,
      isTaylor_transportOperation univDomainEquiv hTaylor⟩

theorem hasTaylor_iff_induced_univ (Γ : Language D) :
    HasTaylor Γ ↔ HasTaylor (Γ.induced Finset.univ) :=
  (hasTaylor_induced_univ_iff Γ).symm

theorem hasTaylor_of_surjective_covered (Γ : Language D) (e : endomorphisms Γ)
    (he : Covered Γ e) (hsurj : Function.Surjective e.val) : HasTaylor Γ := by
  classical
  obtain ⟨A, hA, hrange⟩ := he
  have hfull : A = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro b
    obtain ⟨a, rfl⟩ := hsurj b
    exact hrange a
  have ht := hA.2
  rw [hfull] at ht
  exact (hasTaylor_induced_univ_iff Γ).mp ht

theorem hasTaylor_of_injective_covered (Γ : Language D) (e : endomorphisms Γ)
    (he : Covered Γ e) (hinj : Function.Injective e.val) : HasTaylor Γ :=
  hasTaylor_of_surjective_covered Γ e he (Finite.surjective_of_injective hinj)

variable [Nonempty D]

@[simp]
theorem covered_one_iff_hasTaylor (Γ : Language D) :
    Covered Γ (1 : endomorphisms Γ) ↔ HasTaylor Γ := by
  constructor
  · intro h
    exact hasTaylor_of_surjective_covered Γ 1 h Function.surjective_id
  · intro h
    refine ⟨Finset.univ, ⟨Finset.univ_nonempty, ?_⟩, ?_⟩
    · exact (hasTaylor_induced_univ_iff Γ).mpr h
    · intro a
      exact Finset.mem_univ _

theorem spanCondition_of_hasTaylor (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (h : HasTaylor Γ) : SpanCondition Γ d label := by
  apply Submodule.subset_span
  exact ⟨1, (covered_one_iff_hasTaylor Γ).mpr h, rfl⟩

end FiniteDomain

end ImpDichotomy

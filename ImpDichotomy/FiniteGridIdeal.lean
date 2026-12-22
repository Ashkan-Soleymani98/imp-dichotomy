import ImpDichotomy.GeneratedIdeal

/-!
# Finite-grid ideal membership

Lagrange indicators give an explicit finite-grid Nullstellensatz over the
rational field, without an algebraically closed field extension.
-/

namespace ImpDichotomy

open MvPolynomial
attribute [local instance] Classical.propDecidable

variable {D X : Type} [Fintype D] [DecidableEq D]

theorem lagrangePolynomial_eq_aeval (label : D → ℚ) (x : X) (a : D) :
    lagrangePolynomial label x a =
      Polynomial.aeval (MvPolynomial.X x) (Lagrange.basis Finset.univ label a) := by
  simp [lagrangePolynomial, Lagrange.basis, Lagrange.basisDivisor]

theorem sum_lagrangePolynomial [Nonempty D] (label : D → ℚ)
    (hl : Function.Injective label) (x : X) :
    ∑ a : D, lagrangePolynomial label x a = 1 := by
  simp_rw [lagrangePolynomial_eq_aeval]
  rw [← map_sum, Lagrange.sum_basis (fun _ _ _ _ h => hl h) Finset.univ_nonempty,
    map_one]

theorem lagrangePolynomial_annihilator (label : D → ℚ) (x : X) (a : D) :
    (MvPolynomial.X x - C (label a)) * lagrangePolynomial label x a =
      C (∏ b ∈ Finset.univ.erase a, (label a - label b)⁻¹) * domainPolynomial label x := by
  classical
  rw [lagrangePolynomial, Finset.prod_mul_distrib, ← map_prod]
  rw [domainPolynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  ring

noncomputable def gridIndicator [Fintype X] (label : D → ℚ) (φ : X → D) :
    MvPolynomial X ℚ := ∏ x, lagrangePolynomial label x (φ x)

theorem sum_gridIndicator [Fintype X] [Nonempty D] (label : D → ℚ)
    (hl : Function.Injective label) :
    ∑ φ : X → D, gridIndicator label φ = 1 := by
  classical
  simp only [gridIndicator]
  rw [← Fintype.prod_sum]
  simp_rw [sum_lagrangePolynomial label hl]
  simp

theorem gridIndicator_annihilator_mem [Fintype X] (label : D → ℚ)
    (I : Ideal (MvPolynomial X ℚ))
    (hI : ∀ x, domainPolynomial label x ∈ I) (φ : X → D) (x : X) :
    (MvPolynomial.X x - C (label (φ x))) * gridIndicator label φ ∈ I := by
  classical
  have hlag : (MvPolynomial.X x - C (label (φ x))) *
      lagrangePolynomial label x (φ x) ∈ I := by
    rw [lagrangePolynomial_annihilator]
    exact I.mul_mem_left _ (hI x)
  have h := I.mul_mem_right (∏ y ∈ Finset.univ.erase x,
      lagrangePolynomial label y (φ y)) hlag
  convert h using 1
  rw [gridIndicator, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  ring

/-- Every polynomial acts on a grid indicator by its value at that point. -/
theorem quotient_mul_gridIndicator [Fintype X] (label : D → ℚ)
    (I : Ideal (MvPolynomial X ℚ))
    (hI : ∀ x, domainPolynomial label x ∈ I) (φ : X → D)
    (f : MvPolynomial X ℚ) :
    Ideal.Quotient.mk I f * Ideal.Quotient.mk I (gridIndicator label φ) =
      Ideal.Quotient.mk I (C (evaluate label φ f)) *
        Ideal.Quotient.mk I (gridIndicator label φ) := by
  let q := Ideal.Quotient.mk I
  let E := q (gridIndicator label φ)
  have hx (x : X) : q (MvPolynomial.X x) * E = q (C (label (φ x))) * E := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr
      (gridIndicator_annihilator_mem label I hI φ x)
    change q ((MvPolynomial.X x - C (label (φ x))) * gridIndicator label φ) = 0 at hz
    simpa only [map_mul, map_sub, sub_mul, sub_eq_zero] using hz
  change q f * E = q (C (evaluate label φ f)) * E
  induction f using MvPolynomial.induction_on with
  | C a => simp [evaluate]
  | add p r hp hr =>
    simpa only [map_add, add_mul, evaluate] using congrArg₂ (· + ·) hp hr
  | mul_X p x hp =>
    calc
      q (p * MvPolynomial.X x) * E = q p * (q (MvPolynomial.X x) * E) := by
        rw [map_mul, mul_assoc]
      _ = q p * (q (C (label (φ x))) * E) := by rw [hx]
      _ = q (C (label (φ x))) * (q p * E) := by ring
      _ = q (C (label (φ x))) * (q (C (evaluate label φ p)) * E) := by rw [hp]
      _ = q (C (evaluate label φ (p * MvPolynomial.X x))) * E := by
        simp only [evaluate, map_mul, eval_X, Function.comp_apply]
        ring

/-- An ideal containing all domain equations is determined by its grid zeros. -/
theorem mem_ideal_iff_grid_zeros [Fintype X] [Nonempty D] (label : D → ℚ)
    (hl : Function.Injective label) (I : Ideal (MvPolynomial X ℚ))
    (hI : ∀ x, domainPolynomial label x ∈ I) (f : MvPolynomial X ℚ) :
    f ∈ I ↔ ∀ φ : X → D,
      (∀ g ∈ I, evaluate label φ g = 0) → evaluate label φ f = 0 := by
  classical
  constructor
  · exact fun hf φ hφ => hφ f hf
  · intro hf
    let q := Ideal.Quotient.mk I
    have hz (φ : X → D) : q f * q (gridIndicator label φ) = 0 := by
      by_cases he : ∀ g ∈ I, evaluate label φ g = 0
      · rw [quotient_mul_gridIndicator label I hI, hf φ he, map_zero, map_zero, zero_mul]
      · push_neg at he
        obtain ⟨g, hg, hgne⟩ := he
        have hact := quotient_mul_gridIndicator label I hI φ g
        have hqg : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
        change q g * q (gridIndicator label φ) =
          q (C (evaluate label φ g)) * q (gridIndicator label φ) at hact
        rw [hqg, zero_mul] at hact
        have hunit : IsUnit (q (C (evaluate label φ g))) :=
          (isUnit_iff_ne_zero.mpr hgne).map (q.comp C)
        have hE : q (gridIndicator label φ) = 0 :=
          (hunit.mul_right_eq_zero).mp hact.symm
        rw [hE, mul_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    calc
      q f = q f * q (∑ φ : X → D, gridIndicator label φ) := by
        rw [sum_gridIndicator label hl, map_one, mul_one]
      _ = ∑ φ : X → D, q f * q (gridIndicator label φ) := by rw [map_sum, Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero (fun φ _ => hz φ)

variable {Γ : Language D}

theorem generatedIdeal_grid_zero_iff (P : Instance Γ X) (label : D → ℚ)
    (hl : Function.Injective label) (φ : X → D) :
    (∀ g ∈ P.generatedIdeal label, evaluate label φ g = 0) ↔ φ ∈ P.Solutions := by
  constructor
  · intro h c hc
    have hz := h (c.exclusionPolynomial label)
      (exclusionPolynomial_mem_generatedIdeal P label c hc)
    rw [evaluate_exclusionPolynomial label hl] at hz
    by_contra hn
    rw [if_neg hn] at hz
    exact one_ne_zero hz
  · intro hφ g hg
    exact (mem_vanishingIdeal P label g).mp
      (generatedIdeal_le_vanishingIdeal P label hl hg) φ hφ

/-- Section 2.1, Lemma 2.1(2), for precisely the paper's generators. -/
theorem mem_generatedIdeal_iff [Fintype X] [Nonempty D]
    (P : Instance Γ X) (label : D → ℚ) (hl : Function.Injective label)
    (f : MvPolynomial X ℚ) :
    f ∈ P.generatedIdeal label ↔ ∀ φ ∈ P.Solutions, evaluate label φ f = 0 := by
  rw [mem_ideal_iff_grid_zeros label hl (P.generatedIdeal label)
    (domainPolynomial_mem_generatedIdeal P label)]
  simp only [generatedIdeal_grid_zero_iff P label hl]

theorem generatedIdeal_eq_vanishingIdeal [Fintype X] [Nonempty D]
    (P : Instance Γ X) (label : D → ℚ) (hl : Function.Injective label) :
    P.generatedIdeal label = P.vanishingIdeal label := by
  ext f
  rw [mem_generatedIdeal_iff P label hl, mem_vanishingIdeal]

/-- The unit-ideal case includes inconsistent nullary constraints and no variables. -/
theorem solutions_empty_iff_one_mem_generatedIdeal [Fintype X] [Nonempty D]
    (P : Instance Γ X) (label : D → ℚ) (hl : Function.Injective label) :
    P.Solutions = ∅ ↔ (1 : MvPolynomial X ℚ) ∈ P.generatedIdeal label := by
  rw [mem_generatedIdeal_iff P label hl, Set.eq_empty_iff_forall_notMem]
  simp [evaluate]

theorem solutions_empty_iff_generatedIdeal_eq_top [Fintype X] [Nonempty D]
    (P : Instance Γ X) (label : D → ℚ) (hl : Function.Injective label) :
    P.Solutions = ∅ ↔ P.generatedIdeal label = ⊤ := by
  rw [solutions_empty_iff_one_mem_generatedIdeal P label hl, Ideal.eq_top_iff_one]

theorem generatedIdeal_isRadical [Fintype X] [Nonempty D]
    (P : Instance Γ X) (label : D → ℚ) (hl : Function.Injective label) :
    (P.generatedIdeal label).IsRadical := by
  rw [generatedIdeal_eq_vanishingIdeal P label hl]
  exact Ideal.isRadical_iInf _ (fun _ => (RingHom.ker_isPrime _).isRadical)

end ImpDichotomy

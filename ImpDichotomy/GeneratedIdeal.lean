import ImpDichotomy.Semantics

/-!
# The explicit domain and constraint equations

These are the interpolating equations of Section 2.1. In particular, the
constraint polynomial tests the actual scoped tuple, even when its scope
repeats variables or has arity zero.
-/

namespace ImpDichotomy

open MvPolynomial
attribute [local instance] Classical.propDecidable

variable {D X : Type} [Fintype D] [DecidableEq D]

noncomputable def domainPolynomial (label : D → ℚ) (x : X) : MvPolynomial X ℚ :=
  ∏ a : D, (MvPolynomial.X x - C (label a))

noncomputable def lagrangePolynomial (label : D → ℚ) (x : X) (a : D) :
    MvPolynomial X ℚ :=
  ∏ b ∈ Finset.univ.erase a,
    C ((label a - label b)⁻¹) * (MvPolynomial.X x - C (label b))

omit [DecidableEq D] in
theorem evaluate_domainPolynomial (label : D → ℚ) (φ : X → D) (x : X) :
    evaluate label φ (domainPolynomial label x) = 0 := by
  classical
  simp only [evaluate, domainPolynomial, map_prod, map_sub, eval_X, eval_C]
  apply Finset.prod_eq_zero (Finset.mem_univ (φ x))
  simp [Function.comp_apply]

theorem evaluate_lagrangePolynomial (label : D → ℚ) (hl : Function.Injective label)
    (φ : X → D) (x : X) (a : D) :
    evaluate label φ (lagrangePolynomial label x a) = if φ x = a then 1 else 0 := by
  classical
  simp only [evaluate, lagrangePolynomial, map_prod, map_mul, map_sub, eval_C, eval_X,
    Function.comp_apply]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro b hb
    have hne : label a - label b ≠ 0 := sub_ne_zero.mpr (fun e =>
      (Finset.mem_erase.mp hb).1 (hl e).symm)
    rw [h, inv_mul_cancel₀ hne]
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
    simp

omit [DecidableEq D] in
theorem domainPolynomial_totalDegree_le (label : D → ℚ) (x : X) :
    (domainPolynomial label x).totalDegree ≤ Fintype.card D := by
  classical
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    (∑ a : D, (MvPolynomial.X x - C (label a) : MvPolynomial X ℚ).totalDegree) ≤
        ∑ _a : D, 1 := by
      apply Finset.sum_le_sum
      intro a _
      exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
    _ = Fintype.card D := by simp

theorem lagrangePolynomial_totalDegree_le (label : D → ℚ) (x : X) (a : D) :
    (lagrangePolynomial label x a).totalDegree ≤ Fintype.card D - 1 := by
  classical
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    (∑ b ∈ Finset.univ.erase a,
      (C ((label a - label b)⁻¹) * (MvPolynomial.X x - C (label b))).totalDegree) ≤
        ∑ _b ∈ Finset.univ.erase a, 1 := by
      apply Finset.sum_le_sum
      intro b _
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simpa using MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X x : MvPolynomial X ℚ)
        (label b)
    _ = Fintype.card D - 1 := by simp

variable {Γ : Language D}

noncomputable def Constraint.exclusionPolynomial (c : Constraint Γ X)
    (label : D → ℚ) : MvPolynomial X ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a => a ∉ Γ.table c.symbol),
    ∏ j, lagrangePolynomial label (c.scope j) (a j)

theorem Constraint.exclusionPolynomial_totalDegree_le (c : Constraint Γ X)
    (label : D → ℚ) :
    (c.exclusionPolynomial label).totalDegree ≤ Γ.arity c.symbol * (Fintype.card D - 1) := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    (∑ j, (lagrangePolynomial label (c.scope j) (a j)).totalDegree) ≤
        ∑ _j : Fin (Γ.arity c.symbol), (Fintype.card D - 1) :=
      Finset.sum_le_sum (fun j _ => lagrangePolynomial_totalDegree_le label _ _)
    _ = Γ.arity c.symbol * (Fintype.card D - 1) := by simp

theorem evaluate_tuple_lagrange (label : D → ℚ) (hl : Function.Injective label)
    (φ : X → D) {r : ℕ} (scope : Fin r → X) (a : Fin r → D) :
    evaluate label φ (∏ j, lagrangePolynomial label (scope j) (a j)) =
      if φ ∘ scope = a then 1 else 0 := by
  classical
  change MvPolynomial.eval (label ∘ φ) _ = _
  rw [map_prod]
  have hLag := fun j => evaluate_lagrangePolynomial label hl φ (scope j) (a j)
  simp only [evaluate] at hLag
  simp_rw [hLag]
  by_cases h : φ ∘ scope = a
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j _
    exact if_pos (congrFun h j)
  · rw [if_neg h]
    have hex : ∃ j, φ (scope j) ≠ a j := by
      by_contra hn
      apply h
      funext j
      exact not_ne_iff.mp (not_exists.mp hn j)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem evaluate_exclusionPolynomial (label : D → ℚ) (hl : Function.Injective label)
    (c : Constraint Γ X) (φ : X → D) :
    evaluate label φ (c.exclusionPolynomial label) = if c.Satisfied φ then 0 else 1 := by
  classical
  change MvPolynomial.eval (label ∘ φ) _ = _
  simp only [Constraint.exclusionPolynomial, map_sum]
  have hTuple := fun a => evaluate_tuple_lagrange label hl φ c.scope a
  simp only [evaluate] at hTuple
  simp_rw [hTuple]
  by_cases h : c.Satisfied φ
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    intro a ha
    apply if_neg
    intro he
    exact (Finset.mem_filter.mp ha).2 (he ▸ h)
  · rw [if_neg h]
    rw [Finset.sum_eq_single (φ ∘ c.scope)]
    · exact if_pos rfl
    · intro a _ hne
      exact if_neg (Ne.symm hne)
    · intro hn
      exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

noncomputable def Instance.generatedIdeal (P : Instance Γ X) (label : D → ℚ) :
    Ideal (MvPolynomial X ℚ) :=
  Ideal.span (Set.range (domainPolynomial label) ∪
    {f | ∃ c ∈ P.constraints, f = c.exclusionPolynomial label})

theorem domainPolynomial_mem_generatedIdeal (P : Instance Γ X) (label : D → ℚ) (x : X) :
    domainPolynomial label x ∈ P.generatedIdeal label :=
  Ideal.subset_span (Or.inl ⟨x, rfl⟩)

theorem exclusionPolynomial_mem_generatedIdeal (P : Instance Γ X) (label : D → ℚ)
    (c : Constraint Γ X) (hc : c ∈ P.constraints) :
    c.exclusionPolynomial label ∈ P.generatedIdeal label :=
  Ideal.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem generatedIdeal_le_vanishingIdeal (P : Instance Γ X) (label : D → ℚ)
    (hl : Function.Injective label) : P.generatedIdeal label ≤ P.vanishingIdeal label := by
  apply Ideal.span_le.mpr
  rintro f (⟨x, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact (mem_vanishingIdeal P label _).mpr (fun φ _ =>
      evaluate_domainPolynomial label φ x)
  · apply (mem_vanishingIdeal P label _).mpr
    intro φ hφ
    rw [evaluate_exclusionPolynomial label hl, if_pos (hφ c hc)]

end ImpDichotomy

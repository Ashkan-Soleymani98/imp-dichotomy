import ImpDichotomy.Algorithm.ReducedGroebnerBasis

/-! # Same-degree generation from the truncated reduced Gröbner basis

Only monomial multiples whose product stays in the requested degree are
needed. This is the exact algebraic converse used in paper Corollary 7.2.
-/

namespace ImpDichotomy.Algorithm.Groebner

open scoped MonomialOrder

variable {n d : ℕ}

def boundedGroebnerMultiples (I : Ideal (MvPolynomial (Fin n) ℚ)) (d : ℕ) :
    Set (MvPolynomial (Fin n) ℚ) :=
  {h | ∃ g ∈ reducedGroebnerSet MonomialOrder.degLex I, ∃ α : Fin n →₀ ℕ,
    α.degree + g.totalDegree ≤ d ∧ h = MvPolynomial.monomial α 1 * g}

theorem boundedGroebnerMultiples_mem (I : Ideal (MvPolynomial (Fin n) ℚ))
    {h : MvPolynomial (Fin n) ℚ} (hh : h ∈ boundedGroebnerMultiples I d) :
    h ∈ truncatedIdealSpace I d := by
  obtain ⟨g,hg,α,hdeg,rfl⟩ := hh
  refine ⟨I.mul_mem_left _ hg.1,?_⟩
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_monomial α one_ne_zero]
  exact hdeg

theorem polynomial_multiple_mem_span (I : Ideal (MvPolynomial (Fin n) ℚ))
    (g : reducedGroebnerSet MonomialOrder.degLex I) (q : MvPolynomial (Fin n) ℚ)
    (hbound : (g.val * q).totalDegree ≤ d) :
    q * g.val ∈ Submodule.span ℚ (boundedGroebnerMultiples I d) := by
  classical
  by_cases hq : q = 0
  · simp only [hq,zero_mul,Submodule.zero_mem]
  have hsum : q.totalDegree + g.val.totalDegree ≤ d := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain g.property.2.1 hq] at hbound
    simpa only [Nat.add_comm] using hbound
  rw [MvPolynomial.as_sum q,Finset.sum_mul]
  apply Submodule.sum_mem
  intro α hα
  have hmul : MvPolynomial.monomial α (1 : ℚ) * g.val ∈
      Submodule.span ℚ (boundedGroebnerMultiples I d) :=
    Submodule.subset_span ⟨g.val,g.property,α,
      (Nat.add_le_add_right (MvPolynomial.le_totalDegree hα) _).trans hsum,rfl⟩
  have heq : MvPolynomial.monomial α (q.coeff α) * g.val =
      q.coeff α • (MvPolynomial.monomial α 1 * g.val) := by
    rw [← smul_mul_assoc,MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
  rw [heq]
  exact Submodule.smul_mem _ _ hmul

theorem span_boundedGroebnerMultiples (I : Ideal (MvPolynomial (Fin n) ℚ)) (d : ℕ) :
    Submodule.span ℚ (boundedGroebnerMultiples I d) = truncatedIdealSpace I d := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hh => boundedGroebnerMultiples_mem I hh)
  · intro f hf
    obtain ⟨q,hq,hbound⟩ := grlex_reduced_division_degree_bound I hf.1 hf.2
    rw [hq,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro g _
    exact polynomial_multiple_mem_span I g (q g) (hbound g)

theorem bounded_multiplier_and_generator (_I : Ideal (MvPolynomial (Fin n) ℚ))
    (g : MvPolynomial (Fin n) ℚ) (α : Fin n →₀ ℕ) (h : α.degree+g.totalDegree ≤ d) :
    α.degree ≤ d ∧ g.totalDegree ≤ d := by omega

end ImpDichotomy.Algorithm.Groebner

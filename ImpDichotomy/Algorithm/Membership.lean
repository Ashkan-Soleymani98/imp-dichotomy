import ImpDichotomy.Algorithm.LinearSystem
import ImpDichotomy.Algorithm.IndicatorEquations

/-!
# Algebraic correctness of the ideal-membership linear test

A query is converted to a linear functional on indicators, and ideal membership
is equivalent to that functional vanishing on the assembled system's kernel.
Executable rank testing and binary running time remain separate obligations.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction
open scoped BigOperators

variable {X D : Type} [Fintype D]

noncomputable def coefficientFunctional (d : ℕ) (f : MvPolynomial X ℚ)
    (hf : f.totalDegree ≤ d) : (BoundedMonomial X d → ℚ) →ₗ[ℚ] ℚ := by
  classical
  exact ∑ α : f.support, f.coeff α.val •
    (LinearMap.proj ⟨α.val, (MvPolynomial.le_totalDegree α.property).trans hf⟩ :
      (BoundedMonomial X d → ℚ) →ₗ[ℚ] ℚ)

omit [Fintype D] in
theorem coefficientFunctional_evaluationVector
    (d : ℕ) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d)
    (label : D → ℚ) (φ : X → D) :
    coefficientFunctional d f hf (evaluationVector d label φ) =
      MvPolynomial.eval (label ∘ φ) f := by
  classical
  simp only [coefficientFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, evaluationVector]
  exact Finset.sum_coe_sort f.support
    (fun α => f.coeff α * α.prod (fun x k => label (φ x) ^ k))

noncomputable def indicatorQueryFunctional (d : ℕ) (label : D → ℚ)
    (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    IndicatorSpace X D d →ₗ[ℚ] ℚ :=
  (coefficientFunctional d f hf).comp (numericalMap d label)

theorem indicatorQueryFunctional_indicator
    (d : ℕ) (label : D → ℚ) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d)
    (φ : X → D) :
    indicatorQueryFunctional d label f hf (indicator d φ) = evaluate label φ f := by
  rw [indicatorQueryFunctional, LinearMap.comp_apply, numericalMap_indicator,
    coefficientFunctional_evaluationVector]
  rfl

theorem mem_ideal_iff_indicatorSpan_le_ker
    {Γ : Language D} (d : ℕ) (label : D → ℚ)
    (P : Instance Γ X) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    f ∈ P.vanishingIdeal label ↔
      indicatorSpan d P.Solutions ≤ LinearMap.ker (indicatorQueryFunctional d label f hf) := by
  rw [mem_vanishingIdeal]
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    change indicatorQueryFunctional d label f hf (indicator d φ) = 0
    rw [indicatorQueryFunctional_indicator]
    exact h φ hφ
  · intro h φ hφ
    have hi := h (Submodule.subset_span ⟨φ, hφ, rfl⟩)
    change indicatorQueryFunctional d label f hf (indicator d φ) = 0 at hi
    rwa [indicatorQueryFunctional_indicator] at hi

/-- The exact linear-algebra test at the end of Section 4.2. -/
theorem mem_ideal_iff_vanishes_on_assembledKernel
    [Fintype X] {p : ℕ} [Fact p.Prime] {Γ : Language D}
    (d : ℕ) (t : (ZMod p → D) → D) (hcyc : IsTranslationCyclic t)
    (hidem : ∀ a : D, t (fun _ => a) = a)
    (P : Instance Γ X) (hP : PreservesRelation t P.Solutions)
    (L : LocalEquationData d P.Solutions)
    (label : D → ℚ) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    f ∈ P.vanishingIdeal label ↔
      ∀ z : IndicatorSpace X D d, assembledSystem L z = 0 →
        indicatorQueryFunctional d label f hf z = 0 := by
  rw [mem_ideal_iff_indicatorSpan_le_ker,
    ← ker_assembledSystem d t hcyc hidem P.Solutions hP L]
  rfl

/-- The paper's explicit component-equation membership test, under the ordinary
prime-arity cyclic-polymorphism hypothesis. No local-system hypothesis remains. -/
theorem mem_ideal_iff_explicitSystem_test
    [Fintype X] {p : ℕ} [Fact p.Prime] {Γ : Language D}
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t)
    (P : Instance Γ X) (label : D → ℚ)
    (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    f ∈ P.vanishingIdeal label ↔
      ∀ z : IndicatorSpace X D d,
        assembledSystem (explicitLocalEquationData d P.Solutions) z = 0 →
          indicatorQueryFunctional d label f hf z = 0 := by
  exact mem_ideal_iff_vanishes_on_assembledKernel d (zmodOperation t)
    (zmodOperation_isTranslationCyclic t hcyc) (zmodOperation_idempotent t hidem)
    P (zmodOperation_preservesRelation t P.Solutions
      (polymorphism_preserves_solutions Γ t ht P))
    (explicitLocalEquationData d P.Solutions) label f hf

end ImpDichotomy.Algorithm

import ImpDichotomy.Complexity.TaylorCSPTractability
import ImpDichotomy.Complexity.HomogeneousManifestDichotomy
import ImpDichotomy.Complexity.HomogeneousManifestEquivalence

/-! # Appendix E with the proved finite CSP algorithm

This is the paper's restricted, shared-scale rational table/circuit syntax.
The forward and inverse maps are the actual all-word polynomial binary
programs, and the inverse has degree at most the original fixed `d`.
No claim about unrestricted semilinear CSP instances is made here.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestClassification

variable {D : Type} [Fintype D]

theorem inP_of_span (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) (hspan : SpanCondition Γ d label) :
    InP (HomogeneousInverseReduction.language Γ d label) :=
  HomogeneousManifestComplexity.inP_of_span_and_taylorCSP_inP Γ d label hinj hspan
    TaylorCSPTractability.taylorCSPTractable

theorem dichotomy [Nonempty D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) :
    (SpanCondition Γ d label → InP (HomogeneousInverseReduction.language Γ d label)) ∧
      (¬SpanCondition Γ d label → NPComplete (HomogeneousInverseReduction.language Γ d label)) :=
  HomogeneousManifestDichotomy.dichotomy_of_taylorCSP_inP Γ d label hinj
    TaylorCSPTractability.taylorCSPTractable

theorem classification [Nonempty D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) :
    (SpanCondition Γ d label ∧ InP (HomogeneousInverseReduction.language Γ d label)) ∨
      (¬SpanCondition Γ d label ∧ NPComplete (HomogeneousInverseReduction.language Γ d label)) := by
  classical
  by_cases h : SpanCondition Γ d label
  · exact Or.inl ⟨h,inP_of_span Γ d label hinj h⟩
  · exact Or.inr ⟨h,(dichotomy Γ d label hinj).2 h⟩

theorem binary_equivalence (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) :
    Nonempty (ManyOneReduction (BinaryInput.nonmembershipLanguage Γ d label)
      (HomogeneousInverseReduction.language Γ d label)) ∧
    Nonempty (ManyOneReduction (HomogeneousInverseReduction.language Γ d label)
      (BinaryInput.nonmembershipLanguage Γ d label)) :=
  ⟨⟨HomogeneousManifestForwardReduction.reduction Γ d label hinj⟩,
    ⟨HomogeneousInverseReduction.reduction Γ d label hinj⟩⟩

end ImpDichotomy.Complexity.HomogeneousManifestClassification

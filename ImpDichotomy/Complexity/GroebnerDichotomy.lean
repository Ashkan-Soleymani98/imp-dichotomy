import ImpDichotomy.Complexity.GroebnerMembershipComplexity

/-! # The paper's truncated Gröbner dichotomy with the genuine positive source exposed

The hard direction is unconditional and forces literal P=NP. The positive
direction uses precisely the same actual Taylor-CSP source as the membership
and ideal-basis programs, without a separate Gröbner runtime assumption.
-/

namespace ImpDichotomy.Complexity.GroebnerDichotomy

open SparseCoefficientMachine

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k d : ℕ}

theorem span_iff_exists_program_of_taylorCSP_inP (Γ : Language D) (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hclasses : ¬PEqualsNP)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    SpanCondition Γ d label ↔ ∃ prog : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding prog ∧ SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog := by
  constructor
  · intro hspan
    exact SpanConditionGroebnerOutputs.exists_program_of_taylorCSP_inP Γ label hspan hCSP
  · rintro ⟨prog,htime,hspec⟩
    by_contra hspan
    exact hclasses (GroebnerMembershipComplexity.spanFailure_program_implies_PEqualsNP Γ enumeration label hspan prog htime hspec)

theorem span_iff_exists_generated_program_of_taylorCSP_inP (Γ : Language D) (enumeration : D ≃ Fin k)
    (label : D → ℚ) (hlabel : Function.Injective label) (hclasses : ¬PEqualsNP)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    SpanCondition Γ d label ↔ ∃ prog : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding prog ∧ SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d prog := by
  constructor
  · intro hspan
    exact SpanConditionGroebnerOutputs.exists_generated_program_of_taylorCSP_inP Γ label hlabel hspan hCSP
  · rintro ⟨prog,htime,hspec⟩
    by_contra hspan
    exact hclasses (GroebnerMembershipComplexity.spanFailure_generated_program_implies_PEqualsNP Γ enumeration label hlabel hspan prog htime hspec)

end ImpDichotomy.Complexity.GroebnerDichotomy

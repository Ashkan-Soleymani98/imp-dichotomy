import ImpDichotomy.Complexity.UnconditionalPolynomialOutputs

/-!
# Theorem 1.2: the original-ideal truncated Gröbner output classification

The positive program uses the proved finite Taylor-CSP solver. The hard
direction uses the actual all-word coNP reduction and implies literal
P=NP if such a program exists at a failing degree. Instance-only inputs
discard the supplied polynomial by the checked binary clearing writer.
-/

namespace ImpDichotomy.Complexity.TruncatedGroebnerClassification

open Turing Computability SparseCoefficientMachine

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {d : ℕ}

theorem generated_instance_span_iff_program
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hclasses : ¬PEqualsNP) :
    SpanCondition Γ d label ↔ ∃ program : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding program ∧
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec Γ label d program :=
  InstanceGroebnerComplexity.span_iff_exists_generated_instance_program_of_taylorCSP_inP Γ
    (Fintype.equivFin D) label hlabel hclasses TaylorCSPTractability.taylorCSPTractable

theorem generated_span_iff_program
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hclasses : ¬PEqualsNP) :
    SpanCondition Γ d label ↔ ∃ program : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding program ∧
      SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d program :=
  GroebnerDichotomy.span_iff_exists_generated_program_of_taylorCSP_inP Γ (Fintype.equivFin D) label
    hlabel hclasses TaylorCSPTractability.taylorCSPTractable

theorem generated_instance_output_dichotomy
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) :
    (SpanCondition Γ d label ∧ ∃ program : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding program ∧
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec Γ label d program) ∨
    (¬SpanCondition Γ d label ∧ ∀ program : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding program →
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec Γ label d program → PEqualsNP) := by
  classical
  by_cases hspan : SpanCondition Γ d label
  · exact Or.inl ⟨hspan,UnconditionalPolynomialOutputs.generated_instance_groebner_program Γ label hlabel hspan⟩
  · refine Or.inr ⟨hspan,?_⟩
    intro program htime hspec
    exact InstanceGroebnerComplexity.spanFailure_generated_instance_program_implies_PEqualsNP Γ
      (Fintype.equivFin D) label hlabel hspan program htime hspec

end ImpDichotomy.Complexity.TruncatedGroebnerClassification

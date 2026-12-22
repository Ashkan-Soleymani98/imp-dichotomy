import ImpDichotomy.Complexity.TaylorCSPTractability
import ImpDichotomy.Complexity.GroebnerCertificateOutputs

/-!
# Theorem 1.5 on truncated Gröbner bases and membership certificates

These are actual binary TM2 programs, for each fixed degree. The ideal
versions use the original constraint-generated ideal, the Gröbner order is
graded lexicographic, and successful certificates retain the bound on each
individual multiplier product. No CSP tractability interface is input.
-/

namespace ImpDichotomy.Complexity.UnconditionalPolynomialOutputs

open Turing Computability Algorithm LinearAlgebra SparseCoefficientMachine

variable {D : Type} [Fintype D] {d : ℕ}

theorem truncated_groebner_program (Γ : Language D) (label : D → ℚ) (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List PolynomialData,
      Nonempty (TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding program) ∧
      SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d program :=
  SpanConditionGroebnerOutputs.exists_program_of_taylorCSP_inP Γ label hspan
    TaylorCSPTractability.taylorCSPTractable

theorem generated_truncated_groebner_program [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List PolynomialData,
      Nonempty (TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding program) ∧
      SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d program :=
  SpanConditionGroebnerOutputs.exists_generated_program_of_taylorCSP_inP Γ label hlabel hspan
    TaylorCSPTractability.taylorCSPTractable

theorem generated_instance_groebner_program [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding program ∧
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec Γ label d program := by
  obtain ⟨program,htime,hspec⟩ := InstanceGroebnerComplexity.exists_instance_program_of_taylorCSP_inP
    Γ label hspan TaylorCSPTractability.taylorCSPTractable
  exact ⟨program,htime,hspec.generated hlabel⟩

theorem generated_basis_and_certificate [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label) :
    ∃ (basis : Bits → List PolynomialData) (certificate : Bits → Bool × List PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding GroebnerCertificateMachine.resultEncoding certificate ∧
      SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d basis ∧
      GroebnerCertificateOutputs.GeneratedCertificateSpec Γ label d basis certificate := by
  obtain ⟨basis,certificate,hbasis,hcertificate,hspec,hcertspec⟩ :=
    GroebnerCertificateOutputs.exists_basis_and_certificate_of_taylorCSP_inP Γ label hspan
      TaylorCSPTractability.taylorCSPTractable
  exact ⟨basis,certificate,hbasis,hcertificate,hspec.generated hlabel,hcertspec.generated hlabel⟩

theorem generated_instance_basis_and_certificate [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label) :
    ∃ (basis : Bits → List PolynomialData) (certificate : Bits → Bool × List PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding GroebnerCertificateMachine.resultEncoding certificate ∧
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec Γ label d basis ∧
      GroebnerCertificateOutputs.GeneratedCertificateSpec Γ label d (InstanceGroebnerComplexity.clearedProgram basis) certificate :=
  GroebnerCertificateOutputs.exists_generated_instance_basis_and_certificate_of_taylorCSP_inP Γ label hlabel hspan
    TaylorCSPTractability.taylorCSPTractable

end ImpDichotomy.Complexity.UnconditionalPolynomialOutputs

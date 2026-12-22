import ImpDichotomy.PrescribedThreshold
import ImpDichotomy.Complexity.UnconditionalPolynomialOutputs

/-! # Exact prescribed thresholds with unconditional binary algorithms

The example retains its original rational labels `a ↦ a.val`. For every
`k ≥ 1` its CSP is in P, while generated-ideal membership has threshold
exactly `k`. Below that threshold the actual truncated Gröbner basis and
bounded-product certificate programs are also polynomial time.
-/

namespace ImpDichotomy.Complexity.PrescribedThresholdClassification

open Turing Computability Algorithm LinearAlgebra SparseCoefficientMachine
open PrescribedThreshold

theorem generated_inP_below (k d : ℕ) (hd : d < k) :
    InP (BinaryInput.generatedMembershipLanguage (language k) d (label k)) :=
  PrescribedThreshold.generated_inP_below TaylorCSPTractability.taylorCSPTractable k d hd

theorem classification (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (d < k ∧ InP (BinaryInput.generatedMembershipLanguage (language k) d (label k))) ∨
      (k ≤ d ∧ CoNPComplete (BinaryInput.generatedMembershipLanguage (language k) d (label k))) := by
  by_cases h : d < k
  · exact Or.inl ⟨h,generated_inP_below k d h⟩
  · exact Or.inr ⟨Nat.le_of_not_gt h,
      generated_coNPComplete_at_or_above k hk d (Nat.le_of_not_gt h)⟩

theorem basis_and_certificate_below (k d : ℕ) (hd : d < k) :
    ∃ (basis : Bits → List PolynomialData) (certificate : Bits → Bool × List PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding GroebnerCertificateMachine.resultEncoding certificate ∧
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec (language k) (label k) d basis ∧
      GroebnerCertificateOutputs.GeneratedCertificateSpec (language k) (label k) d
        (InstanceGroebnerComplexity.clearedProgram basis) certificate :=
  UnconditionalPolynomialOutputs.generated_instance_basis_and_certificate (language k) (label k)
    (label_injective k) (spanCondition_below k d hd (label k))

end ImpDichotomy.Complexity.PrescribedThresholdClassification

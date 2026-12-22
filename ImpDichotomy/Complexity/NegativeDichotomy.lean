import ImpDichotomy.Complexity.CookLevin
import ImpDichotomy.Complexity.NegativeDichotomyFromBoolean

/-!
# Unconditional negative branch of the degree-by-degree IMP dichotomy

The NP-complete Boolean source is now proved from actual finite-machine
verifiers. All maps use the original bit syntax and certified polynomial
TM2 runtime; the ideal-membership degree is the same fixed target degree.
-/

namespace ImpDichotomy.Complexity.NegativeDichotomy

open Reduction

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

theorem core_satisfiability_npComplete (Γ : Language D) (enumeration : D ≃ Fin k)
    (hcore : IsCore Γ) (hnot : ¬HasTaylor Γ) :
    NPComplete (CSPBinary.satisfiabilityLanguage Γ) :=
  NegativeFromBoolean.core_satisfiability_npComplete BooleanNAE.language CookLevin.boolean_nae_npComplete
    Γ enumeration hcore hnot

theorem spanFailure_coNPComplete (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hspan : ¬SpanCondition Γ d label) :
    CoNPComplete (BinaryInput.membershipLanguage Γ d label) :=
  NegativeFromBoolean.spanFailure_coNPComplete BooleanNAE.language CookLevin.boolean_nae_npComplete
    Γ d enumeration label hspan

theorem spanFailure_generated_coNPComplete (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label)
    (hspan : ¬SpanCondition Γ d label) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) :=
  NegativeFromBoolean.spanFailure_generated_coNPComplete BooleanNAE.language CookLevin.boolean_nae_npComplete
    Γ d enumeration label hlabel hspan

end ImpDichotomy.Complexity.NegativeDichotomy

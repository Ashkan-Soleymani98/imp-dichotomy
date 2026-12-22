import ImpDichotomy.Complexity.CoreConstantsManyOneReduction
import ImpDichotomy.Complexity.NonTaylorCoreConstruction
import ImpDichotomy.Complexity.CSPSatisfiabilityComplexity
import ImpDichotomy.Complexity.IdealMembershipComplexity

/-! # Negative complexity assembly with an explicit Boolean source theorem

All reductions and upper bounds here are actual binary-machine results.
The only NP-completeness input is named explicitly: a fixed finite Boolean
CSP language `Δ` together with a proof that its concrete bit language is
NP-complete. Proving such a source theorem by Cook–Levin remains separate.
-/

namespace ImpDichotomy.Complexity.NegativeFromBoolean

open Reduction

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

theorem core_satisfiability_npComplete (Δ : Language (Fin 2))
    (hΔ : NPComplete (CSPBinary.satisfiabilityLanguage Δ))
    (Γ : Language D) (enumeration : D ≃ Fin k) (hcore : IsCore Γ) (hnot : ¬HasTaylor Γ) :
    NPComplete (CSPBinary.satisfiabilityLanguage Γ) := by
  obtain ⟨r⟩ := CoreConstantsBinary.exists_boolean_reduction_of_nonempty Γ hcore enumeration hnot Δ
  exact NPComplete.of_manyOneReduction hΔ r (CSPBinary.satisfiabilityLanguage_inNP Γ enumeration)

/-- The whole Boolean-unsatisfiability reduction is available independently
of any NP-hardness claim about that fixed Boolean language. -/
theorem spanFailure_reduces_boolean_unsatisfiability (Δ : Language (Fin 2))
    (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hspan : ¬SpanCondition Γ d label) :
    Nonempty (ManyOneReduction (CSPBinary.unsatisfiabilityLanguage Δ)
      (BinaryInput.membershipLanguage Γ d label)) := by
  classical
  obtain ⟨e,b,values,A,_,_,hA,hcore,hnot,⟨r⟩⟩ :=
    spanFailure_reduces_nonTaylor_core Γ d enumeration label hspan
  obtain ⟨a,ha⟩ := hA
  letI : Nonempty A := ⟨⟨a,ha⟩⟩
  obtain ⟨s⟩ := CoreConstantsBinary.exists_boolean_reduction_of_nonempty
    ((Algorithm.NumberedConstants.language Γ values).induced A) hcore (Fintype.equivFin A) hnot Δ
  exact ⟨s.complement.trans r⟩

theorem spanFailure_coNPComplete (Δ : Language (Fin 2))
    (hΔ : NPComplete (CSPBinary.satisfiabilityLanguage Δ))
    (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hspan : ¬SpanCondition Γ d label) :
    CoNPComplete (BinaryInput.membershipLanguage Γ d label) := by
  classical
  obtain ⟨e,b,values,A,_,_,hA,hcore,hnot,⟨r⟩⟩ :=
    spanFailure_reduces_nonTaylor_core Γ d enumeration label hspan
  obtain ⟨a,ha⟩ := hA
  letI : Nonempty A := ⟨⟨a,ha⟩⟩
  have hNP := core_satisfiability_npComplete Δ hΔ
    ((Algorithm.NumberedConstants.language Γ values).induced A) (Fintype.equivFin A) hcore hnot
  have hCoNP : CoNPComplete (CSPBinary.unsatisfiabilityLanguage ((Algorithm.NumberedConstants.language Γ values).induced A)) :=
    complement_npComplete hNP
  exact CoNPComplete.of_manyOneReduction hCoNP r (membershipLanguage_inCoNP Γ d enumeration label)

theorem spanFailure_generated_coNPComplete (Δ : Language (Fin 2))
    (hΔ : NPComplete (CSPBinary.satisfiabilityLanguage Δ))
    (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hlabel : Function.Injective label) (hspan : ¬SpanCondition Γ d label) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hlabel]
  exact spanFailure_coNPComplete Δ hΔ Γ d enumeration label hspan

end ImpDichotomy.Complexity.NegativeFromBoolean

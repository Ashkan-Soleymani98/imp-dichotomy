import ImpDichotomy.Complexity.HomogeneousInverseReduction
import ImpDichotomy.Complexity.MachineBinaryVerifier
import ImpDichotomy.Complexity.NPClosure
import ImpDichotomy.Complexity.SpanConditionPolynomialTime

/-! # Concrete complexity consequences of the checked inverse compiler

Restricted manifest satisfiability is in binary-time NP unconditionally.
The positive implication reuses actual ideal-membership algorithms; its
Taylor-CSP source interface remains explicit until that independent solver
is supplied. These are statements about the restricted manifest syntax.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestComplexity

variable {D : Type} [Fintype D]

theorem inNP (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) :
    InNP (HomogeneousInverseReduction.language Γ d label) := by
  classical
  exact InNP.of_manyOneReduction (HomogeneousInverseReduction.reduction Γ d label hinj)
    (nonmembershipLanguage_inNP Γ d (Fintype.equivFin D) label)

theorem inP_of_membership_inP (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) (h : InP (BinaryInput.membershipLanguage Γ d label)) :
    InP (HomogeneousInverseReduction.language Γ d label) := by
  have hn : InP (BinaryInput.nonmembershipLanguage Γ d label) := by
    simpa only [BinaryInput.membershipLanguage,compl_compl] using h.complement
  exact InP.of_manyOneReduction (HomogeneousInverseReduction.reduction Γ d label hinj) hn

theorem inP_of_span_and_taylorCSP_inP (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    InP (HomogeneousInverseReduction.language Γ d label) :=
  inP_of_membership_inP Γ d label hinj
    (SpanConditionMachine.membership_inP_of_taylorCSP_inP Γ label hspan hCSP)

end ImpDichotomy.Complexity.HomogeneousManifestComplexity

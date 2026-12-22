import ImpDichotomy.Complexity.HomogeneousManifestForwardReduction
import ImpDichotomy.Complexity.HomogeneousManifestComplexity
import ImpDichotomy.Complexity.NegativeDichotomy

/-! # Complexity of the explicitly restricted homogeneous circuit family

Both reductions are actual binary-time programs on all words. Thus the
restricted rational table/circuit syntax has the same computational degree
as nonmembership. Its NP upper bound and span-failure hardness are
unconditional. The positive Taylor-CSP algorithm interface remains explicit
here, exactly as in the existing positive IMP theorem.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestDichotomy

variable {D : Type} [Fintype D]

theorem complement_coNPComplete {L : DecisionLanguage} (h : CoNPComplete L) : NPComplete Lᶜ := by
  constructor
  · exact h.1
  · intro K hK
    have hc : InCoNP Kᶜ := by simpa only [InCoNP,compl_compl] using hK
    obtain ⟨r⟩:=h.2 Kᶜ hc
    simpa only [compl_compl] using
      (show Nonempty (ManyOneReduction (Kᶜ)ᶜ Lᶜ) from ⟨r.complement⟩)

theorem spanFailure_npComplete [Nonempty D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) (hspan : ¬SpanCondition Γ d label) :
    NPComplete (HomogeneousInverseReduction.language Γ d label) := by
  classical
  have hc:=NegativeDichotomy.spanFailure_coNPComplete Γ d (Fintype.equivFin D) label hspan
  have hn : NPComplete (BinaryInput.nonmembershipLanguage Γ d label) := by
    simpa only [BinaryInput.membershipLanguage,compl_compl] using complement_coNPComplete hc
  exact hn.of_manyOneReduction (HomogeneousManifestForwardReduction.reduction Γ d label hinj)
    (HomogeneousManifestComplexity.inNP Γ d label hinj)

theorem dichotomy_of_taylorCSP_inP [Nonempty D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    (SpanCondition Γ d label → InP (HomogeneousInverseReduction.language Γ d label)) ∧
      (¬SpanCondition Γ d label → NPComplete (HomogeneousInverseReduction.language Γ d label)) :=
  ⟨fun h => HomogeneousManifestComplexity.inP_of_span_and_taylorCSP_inP Γ d label hinj h hCSP,
    spanFailure_npComplete Γ d label hinj⟩

end ImpDichotomy.Complexity.HomogeneousManifestDichotomy

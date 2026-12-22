import ImpDichotomy.Complexity.NegativeDichotomy
import ImpDichotomy.Complexity.SpanConditionPolynomialTime
import ImpDichotomy.Preprocessing.SpanCheck
import ImpDichotomy.Threshold

/-!
# Degree classification with the exact remaining positive source

The finite span checker, negative branch and all threshold hardness
consequences are unconditional. Only the positive finite Taylor-CSP InP
theorem remains a hypothesis in the combined classification below.
-/

namespace ImpDichotomy.Complexity.DegreeClassification

open Turing Computability

def TaylorCSPTractable : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
    HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

theorem generated_degree_classification (hCSP : TaylorCSPTractable)
    (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hlabel : Function.Injective label) :
    (SpanCondition Γ d label ∧ InP (BinaryInput.generatedMembershipLanguage Γ d label)) ∨
    (¬SpanCondition Γ d label ∧ CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label)) := by
  classical
  by_cases hspan : SpanCondition Γ d label
  · exact Or.inl ⟨hspan,SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP
      Γ label hlabel hspan hCSP⟩
  · exact Or.inr ⟨hspan,NegativeDichotomy.spanFailure_generated_coNPComplete Γ d enumeration label hlabel hspan⟩

theorem span_checker_true_inP (hCSP : TaylorCSPTractable)
    (Γ : Language D) (d : ℕ) (label : D → ℚ) (hlabel : Function.Injective label)
    (h : Preprocessing.spanConditionCheck Γ d label = true) :
    InP (BinaryInput.generatedMembershipLanguage Γ d label) :=
  SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP Γ label hlabel
    ((Preprocessing.spanConditionCheck_eq_true Γ d label).mp h) hCSP

theorem span_checker_false_coNPComplete (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label)
    (h : Preprocessing.spanConditionCheck Γ d label = false) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) := by
  apply NegativeDichotomy.spanFailure_generated_coNPComplete Γ d enumeration label hlabel
  intro hspan
  have ht := (Preprocessing.spanConditionCheck_eq_true Γ d label).mpr hspan
  rw [h] at ht
  exact Bool.noConfusion ht

theorem at_or_above_threshold_coNPComplete (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label)
    (h : degreeThreshold Γ label ≤ (d : WithTop ℕ)) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) := by
  apply NegativeDichotomy.spanFailure_generated_coNPComplete Γ d enumeration label hlabel
  intro hspan
  have hlt := (spanCondition_iff_lt_degreeThreshold Γ label d).mp hspan
  exact (not_lt_of_ge h) hlt

theorem below_threshold_inP (hCSP : TaylorCSPTractable)
    (Γ : Language D) (d : ℕ) (label : D → ℚ) (hlabel : Function.Injective label)
    (h : (d : WithTop ℕ) < degreeThreshold Γ label) :
    InP (BinaryInput.generatedMembershipLanguage Γ d label) :=
  SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP Γ label hlabel
    ((spanCondition_iff_lt_degreeThreshold Γ label d).mpr h) hCSP

theorem all_large_degrees_coNPComplete (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label)
    (hnot : ¬HasTaylor Γ) (hd : (Fintype.card D).choose 2 ≤ d) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) :=
  NegativeDichotomy.spanFailure_generated_coNPComplete Γ d enumeration label hlabel
    (not_spanCondition_mono Γ label hd (not_spanCondition_at_choose_two Γ label hlabel hnot))

theorem threshold_zero_hard_all (Γ : Language D) (enumeration : D ≃ Fin k)
    (label : D → ℚ) (hlabel : Function.Injective label)
    (hnone : ¬∃ e : endomorphisms Γ, Covered Γ e) (d : ℕ) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) :=
  NegativeDichotomy.spanFailure_generated_coNPComplete Γ d enumeration label hlabel
    (not_spanCondition_mono Γ label (Nat.zero_le d)
      (fun h => hnone ((spanCondition_zero_iff Γ label).mp h)))

end ImpDichotomy.Complexity.DegreeClassification

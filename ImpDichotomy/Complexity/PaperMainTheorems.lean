import ImpDichotomy.Complexity.TaylorCSPTractability
import ImpDichotomy.Complexity.PaperBasisOutputs
import ImpDichotomy.Preprocessing.SpanCheck

/-! # Unconditional degree-by-degree dichotomy and reconstruction outputs

Theorem 1.2 classifies membership in the original generated ideal.
The finite-span test is executable. Each positive output is a
polynomial binary-time program, with the paper's binomial bound on actual
spanning solutions. The negative branch uses the checked fixed-degree
many-one reductions. No CSP theorem remains a hypothesis.
-/

namespace ImpDichotomy.Complexity.PaperMainTheorems

open Turing Computability Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

def PositiveOutputPrograms (Γ : Language D) (d : ℕ) (label : D→ℚ) : Prop :=
  ∃ (points : Bits→List (List D))
    (evaluations : Bits→List (List RationalCoefficient))
    (polynomials : Bits→List (List SparseQueryMachine.TermData)),
    Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) ∧
    Nonempty (TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding evaluations) ∧
    Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding polynomials) ∧
    SpanConditionSolutionBasis.PointBasisSpec Γ label d points ∧
    SpanConditionBasisOutputs.EvaluationBasisSpec Γ label d evaluations ∧
    SpanConditionBasisOutputs.GeneratedIdealBasisSpec Γ label d polynomials ∧
    ∀q : Input Γ d,
      (points ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d ∧
      (evaluations ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d ∧
      (polynomials ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d

theorem inP_of_span (Γ : Language D) (d : ℕ) (label : D→ℚ) (hlabel : Function.Injective label)
    (hspan : SpanCondition Γ d label) : InP (BinaryInput.generatedMembershipLanguage Γ d label) :=
  SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP Γ label hlabel hspan
    TaylorCSPTractability.taylorCSPTractable

theorem outputs_of_span (Γ : Language D) (d : ℕ) (label : D→ℚ) (hlabel : Function.Injective label)
    (hspan : SpanCondition Γ d label) : PositiveOutputPrograms Γ d label :=
  PaperBasisOutputs.positive_output_programs Γ label hlabel hspan

theorem coNPComplete_of_not_span (Γ : Language D) (d : ℕ) (enumeration : D≃Fin k)
    (label : D→ℚ) (hlabel : Function.Injective label) (hspan : ¬SpanCondition Γ d label) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) :=
  NegativeDichotomy.spanFailure_generated_coNPComplete Γ d enumeration label hlabel hspan

theorem theorem_1_2 (Γ : Language D) (d : ℕ) (enumeration : D≃Fin k)
    (label : D→ℚ) (hlabel : Function.Injective label) :
    (SpanCondition Γ d label ∧ InP (BinaryInput.generatedMembershipLanguage Γ d label) ∧
      PositiveOutputPrograms Γ d label) ∨
    (¬SpanCondition Γ d label ∧ CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label)) := by
  classical
  by_cases hs : SpanCondition Γ d label
  · exact Or.inl ⟨hs,inP_of_span Γ d label hlabel hs,outputs_of_span Γ d label hlabel hs⟩
  · exact Or.inr ⟨hs,coNPComplete_of_not_span Γ d enumeration label hlabel hs⟩

def span_decider (Γ : Language D) (d : ℕ) (label : D→ℚ) : Decidable (SpanCondition Γ d label) :=
  Preprocessing.spanConditionDecider Γ d label

theorem span_check_correct (Γ : Language D) (d : ℕ) (label : D→ℚ) :
    Preprocessing.spanConditionCheck Γ d label=true ↔ SpanCondition Γ d label :=
  Preprocessing.spanConditionCheck_eq_true Γ d label

theorem classification_from_check (Γ : Language D) (d : ℕ) (enumeration : D≃Fin k)
    (label : D→ℚ) (hlabel : Function.Injective label) :
    if Preprocessing.spanConditionCheck Γ d label then
      InP (BinaryInput.generatedMembershipLanguage Γ d label) ∧ PositiveOutputPrograms Γ d label
    else CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label) := by
  split
  · rename_i h
    have hs := (span_check_correct Γ d label).mp h
    exact ⟨inP_of_span Γ d label hlabel hs,outputs_of_span Γ d label hlabel hs⟩
  · rename_i h
    exact coNPComplete_of_not_span Γ d enumeration label hlabel
      (fun hs=>h ((span_check_correct Γ d label).mpr hs))

theorem theorem_1_3 (Γ : Language D) (d : ℕ) (enumeration : D≃Fin k)
    (label : D→ℚ) (hlabel : Function.Injective label)
    (ht : HasTaylor (NumberedSingletons.language Γ enumeration)) :
    InP (BinaryInput.generatedMembershipLanguage Γ d label) ∧ PositiveOutputPrograms Γ d label := by
  have hΓ := (NumberedSingletons.hasTaylor_language_iff Γ enumeration).mp ht
  have hs := spanCondition_of_hasTaylor Γ d label hΓ
  exact ⟨inP_of_span Γ d label hlabel hs,outputs_of_span Γ d label hlabel hs⟩

-- Keep the original public name available to users of the first release.
alias theorem_1_1 := theorem_1_2

end ImpDichotomy.Complexity.PaperMainTheorems

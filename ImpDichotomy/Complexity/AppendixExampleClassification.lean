import ImpDichotomy.Examples.RetractionDegree
import ImpDichotomy.Examples.LargerTaylorCover
import ImpDichotomy.Complexity.UnconditionalPolynomialOutputs

/-! # Computational positive cases of Supplements C and D

The existing example modules prove the literal thresholds and hardness
statements. These theorems supply the actual binary positive algorithms,
with the unchanged rational labels, from the proved Taylor-CSP solver.
-/

namespace ImpDichotomy.Complexity.AppendixExampleClassification

theorem retraction_generated_inP (d : ℕ) (hd : d < 2) :
    InP (BinaryInput.generatedMembershipLanguage Examples.RetractionDegree.language d
      Examples.RetractionDegree.label) :=
  SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP
    Examples.RetractionDegree.language Examples.RetractionDegree.label
    Examples.RetractionDegree.label_injective
    ((Examples.RetractionDegree.spanCondition_iff d).mpr hd)
    TaylorCSPTractability.taylorCSPTractable

theorem largerCover_generated_inP (d : ℕ) (hd : d < 3) :
    InP (BinaryInput.generatedMembershipLanguage Examples.LargerTaylorCover.language d
      Examples.LargerTaylorCover.label) :=
  SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP
    Examples.LargerTaylorCover.language Examples.LargerTaylorCover.label
    Examples.LargerTaylorCover.label_injective
    ((Examples.LargerTaylorCover.spanCondition_iff d).mpr hd)
    TaylorCSPTractability.taylorCSPTractable

theorem retraction_classification (d : ℕ) :
    (d < 2 ∧ InP (BinaryInput.generatedMembershipLanguage Examples.RetractionDegree.language d
      Examples.RetractionDegree.label)) ∨
    (2 ≤ d ∧ CoNPComplete (BinaryInput.generatedMembershipLanguage Examples.RetractionDegree.language d
      Examples.RetractionDegree.label)) := by
  by_cases h : d < 2
  · exact Or.inl ⟨h,retraction_generated_inP d h⟩
  · exact Or.inr ⟨Nat.le_of_not_gt h,
      Examples.RetractionDegree.generated_coNPComplete d (Nat.le_of_not_gt h)⟩

theorem largerCover_classification (d : ℕ) :
    (d < 3 ∧ InP (BinaryInput.generatedMembershipLanguage Examples.LargerTaylorCover.language d
      Examples.LargerTaylorCover.label)) ∨
    (3 ≤ d ∧ CoNPComplete (BinaryInput.generatedMembershipLanguage Examples.LargerTaylorCover.language d
      Examples.LargerTaylorCover.label)) := by
  by_cases h : d < 3
  · exact Or.inl ⟨h,largerCover_generated_inP d h⟩
  · exact Or.inr ⟨Nat.le_of_not_gt h,
      Examples.LargerTaylorCover.generated_coNPComplete d (Nat.le_of_not_gt h)⟩

end ImpDichotomy.Complexity.AppendixExampleClassification

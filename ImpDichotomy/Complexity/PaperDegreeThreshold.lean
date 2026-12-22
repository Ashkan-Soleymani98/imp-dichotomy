import ImpDichotomy.Complexity.PaperMainTheorems

/-! # Corollary 1.4 without a CSP tractability hypothesis

The same rational domain labels and original generated ideal are used at
every degree. The singleton expansion is the literal numbered language.
-/

namespace ImpDichotomy.Complexity.PaperDegreeThreshold

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

theorem below_inP (Γ : Language D) (label : D → ℚ) (hinj : Function.Injective label)
    (d : ℕ) (hd : (d : WithTop ℕ) < degreeThreshold Γ label) :
    InP (BinaryInput.generatedMembershipLanguage Γ d label) :=
  DegreeClassification.below_threshold_inP TaylorCSPTractability.taylorCSPTractable Γ d label hinj hd

theorem classification (Γ : Language D) (domain : D≃Fin k) (label : D → ℚ)
    (hinj : Function.Injective label) (d : ℕ) :
    ((d : WithTop ℕ) < degreeThreshold Γ label ∧
      InP (BinaryInput.generatedMembershipLanguage Γ d label) ∧
      PaperMainTheorems.PositiveOutputPrograms Γ d label) ∨
    (degreeThreshold Γ label ≤ (d : WithTop ℕ) ∧
      CoNPComplete (BinaryInput.generatedMembershipLanguage Γ d label)) := by
  by_cases h : (d : WithTop ℕ) < degreeThreshold Γ label
  · exact Or.inl ⟨h,below_inP Γ label hinj d h,
      PaperMainTheorems.outputs_of_span Γ d label hinj
        ((spanCondition_iff_lt_degreeThreshold Γ label d).mpr h)⟩
  · exact Or.inr ⟨le_of_not_gt h,
      DegreeClassification.at_or_above_threshold_coNPComplete Γ d domain label hinj (le_of_not_gt h)⟩

omit [DecidableEq D] in
theorem infinite_iff_singleton_taylor (Γ : Language D) (domain : D≃Fin k)
    (label : D → ℚ) (hinj : Function.Injective label) :
    degreeThreshold Γ label=⊤ ↔ HasTaylor (NumberedSingletons.language Γ domain) :=
  (degreeThreshold_eq_top_iff Γ label hinj).trans
    (NumberedSingletons.hasTaylor_language_iff Γ domain).symm

omit [DecidableEq D] [Nonempty D] in
theorem finite_bound_of_no_singleton_taylor (Γ : Language D) (domain : D≃Fin k)
    (label : D → ℚ) (hinj : Function.Injective label)
    (hnot : ¬HasTaylor (NumberedSingletons.language Γ domain)) :
    degreeThreshold Γ label ≤ ((Fintype.card D).choose 2 : ℕ) :=
  degreeThreshold_le_choose_two Γ label hinj
    (fun ht => hnot ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr ht))

end ImpDichotomy.Complexity.PaperDegreeThreshold

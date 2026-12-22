import ImpDichotomy.Preprocessing.ExponentCoordinates

/-!
# Deciding the finite-span criterion

The matrix contains one row for every endofunction, with a zero row for
functions lacking a Taylor cover. Its columns are bounded-exponent functions.
The executable rational rank test is exact for the paper's span condition.
Truncated finite enumerations eliminate into the subsingleton `Decidable`
type, so no arbitrary enumeration is used as computational data.
-/

namespace ImpDichotomy.Preprocessing

open LinearAlgebra

variable {D : Type} [Fintype D] [DecidableEq D]

def preprocessingRow (d : ℕ) (label : D → ℚ)
    (c : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (e : D → D) : Row (Fintype.card (ExponentCoordinate D d)) :=
  fun i => exponentVector d label e (c.symm i)

def preprocessingRows (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (c : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (g : (D → D) ≃ Fin (Fintype.card (D → D))) :
    List (Row (Fintype.card (ExponentCoordinate D d))) :=
  List.ofFn (fun i => if g.symm i ∈ coveredFunctions Γ then preprocessingRow d label c (g.symm i) else 0)

theorem preprocessingRows_span_eq (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (c : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (g : (D → D) ≃ Fin (Fintype.card (D → D))) :
    rowSpan (preprocessingRows Γ d label c g) =
      (coveredEvaluationSpace Γ d label).map (coordinateLinearEquiv d c).toLinearMap := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
    rw [← hi]
    by_cases hcov : g.symm i ∈ coveredFunctions Γ
    · simp only [if_pos hcov]
      obtain ⟨he, hcover⟩ := (mem_coveredFunctions Γ (g.symm i)).mp hcov
      let e : endomorphisms Γ := ⟨g.symm i, he⟩
      have heval : evaluationVector d label e.val ∈ coveredEvaluationSpace Γ d label :=
        Submodule.subset_span ⟨e, hcover, rfl⟩
      exact ⟨evaluationVector d label e.val, heval, coordinateLinearEquiv_evaluationVector d c label e.val⟩
    · simp only [if_neg hcov]
      exact Submodule.zero_mem _
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro v ⟨e, he, rfl⟩
    change coordinateLinearEquiv d c (evaluationVector d label e.val) ∈
      rowSpan (preprocessingRows Γ d label c g)
    rw [coordinateLinearEquiv_evaluationVector]
    have hcov : e.val ∈ coveredFunctions Γ := (mem_coveredFunctions Γ e.val).mpr ⟨e.property, he⟩
    apply row_mem_rowSpan
    apply List.mem_ofFn.mpr
    refine ⟨g e.val, ?_⟩
    simp only [Equiv.symm_apply_apply, if_pos hcov]
    rfl

def spanCheckWithEquivs (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (c : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (g : (D → D) ≃ Fin (Fintype.card (D → D))) : Bool :=
  rowSpanCheck (preprocessingRows Γ d label c g) (preprocessingRow d label c id)

theorem spanCheckWithEquivs_eq_true (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (c : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (g : (D → D) ≃ Fin (Fintype.card (D → D))) :
    spanCheckWithEquivs Γ d label c g = true ↔ SpanCondition Γ d label := by
  rw [spanCheckWithEquivs, rowSpanCheck_eq_true_iff, preprocessingRows_span_eq]
  change preprocessingRow d label c id ∈
      (coveredEvaluationSpace Γ d label).map (coordinateLinearEquiv d c).toLinearMap ↔
    evaluationVector d label id ∈ coveredEvaluationSpace Γ d label
  unfold preprocessingRow
  rw [← coordinateLinearEquiv_evaluationVector d c label id]
  constructor
  · rintro ⟨v, hv, heq⟩
    have hvid : v = evaluationVector d label id := (coordinateLinearEquiv d c).injective heq
    exact hvid ▸ hv
  · intro h
    exact ⟨evaluationVector d label id, h, rfl⟩

def spanDeciderWithEquivs (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (c : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (g : (D → D) ≃ Fin (Fintype.card (D → D))) : Decidable (SpanCondition Γ d label) :=
  decidable_of_iff (spanCheckWithEquivs Γ d label c g = true) (spanCheckWithEquivs_eq_true Γ d label c g)

def spanConditionDecider (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    Decidable (SpanCondition Γ d label) :=
  Trunc.lift
    (fun c => Trunc.lift (fun g => spanDeciderWithEquivs Γ d label c g)
      (fun _ _ => Subsingleton.elim _ _) (Fintype.truncEquivFin (D → D)))
    (fun _ _ => Subsingleton.elim _ _) (Fintype.truncEquivFin (ExponentCoordinate D d))

def spanConditionCheck (Γ : Language D) (d : ℕ) (label : D → ℚ) : Bool :=
  @decide (SpanCondition Γ d label) (spanConditionDecider Γ d label)

theorem spanConditionCheck_eq_true (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    spanConditionCheck Γ d label = true ↔ SpanCondition Γ d label := by
  simp only [spanConditionCheck, decide_eq_true_eq]

end ImpDichotomy.Preprocessing

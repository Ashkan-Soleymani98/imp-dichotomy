import ImpDichotomy.Complexity.MachineEvaluationPruning

/-! # Exact original numerical-span preservation by the actual point pruner -/

namespace ImpDichotomy.Complexity.EvaluationPruningMachine

open Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {n d : ℕ}

omit [Fintype D] in
theorem numericalSpan_list_eq_range (label : D → ℚ) (items : List (Fin n → D)) :
    numericalSpan d label {φ | φ ∈ items} =
      Submodule.span ℚ (Set.range (fun i : Fin items.length => evaluationVector d label (items.get i))) := by
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hφ
    exact ⟨i, congrArg (evaluationVector d label) hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨items.get i, List.get_mem items i, rfl⟩

theorem selectedFiniteSpan_map (label : D → ℚ) (items : List (Fin n → D)) :
    (selectedEvaluationSpan (finiteMonomialEvaluation d label) items).map
      (finiteNumericalCoordinatesEquiv n d).toLinearMap = numericalSpan d label {φ | φ ∈ items} := by
  rw [selectedEvaluationSpan_eq_span_range, Submodule.map_span, ← Set.range_comp, numericalSpan_list_eq_range]
  simp only [Function.comp_def, LinearEquiv.coe_coe, coordinates_finiteMonomialEvaluation]

theorem prune_spec (label : D → ℚ) (items : List (Fin n → D)) :
    ∃ selected : List (Fin n → D),
      prune label d (items.map List.ofFn, List.replicate n ()) = selected.map List.ofFn ∧
      (∀ φ ∈ selected, φ ∈ items) ∧
      LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d label (selected.get i)) ∧
      numericalSpan d label {φ | φ ∈ selected} = numericalSpan d label {φ | φ ∈ items} ∧
      selected.length ≤ (n+d).choose d := by
  let selected := evaluationPrune (finiteMonomialEvaluation d label) items
  have hind := evaluationPrune_independent (finiteMonomialEvaluation d label) items
  have hspan := evaluationPrune_span (finiteMonomialEvaluation d label) items
  refine ⟨selected, prune_canonical label items, ?_, ?_, ?_, ?_⟩
  · exact evaluationPrune_sound (finiteMonomialEvaluation d label) {φ | φ ∈ items} items (fun _ h => h)
  · have hi := hind.map' (finiteNumericalCoordinatesEquiv n d).toLinearMap
      (LinearMap.ker_eq_bot.mpr (finiteNumericalCoordinatesEquiv n d).injective)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, coordinates_finiteMonomialEvaluation, selected] using hi
  · have hm := congrArg (fun U : Submodule ℚ (Row (finiteMonomials n d).length) =>
      U.map (finiteNumericalCoordinatesEquiv n d).toLinearMap) hspan
    dsimp only at hm
    simpa only [selectedFiniteSpan_map, selected] using hm
  · rw [← finiteMonomials_length]
    exact evaluationPrune_length_le (finiteMonomialEvaluation d label) items

end ImpDichotomy.Complexity.EvaluationPruningMachine

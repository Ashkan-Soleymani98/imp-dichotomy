import ImpDichotomy.Complexity.MachineSolutionBasisIteration

/-! # Exact actual-solution basis semantics of the compiled greedy iteration -/

namespace ImpDichotomy.Complexity.SolutionBasisIterationMachine

open Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d s : ℕ}

omit [Fintype D] in
theorem fold_inactive (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (xs : List Unit) (selected : List (List D))
    (raw : BinaryInput.Unbounded.InputData) :
    FoldMachine.fold (step Γ domain label d default decider) xs (false, selected, raw) = (false, selected, raw) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [FoldMachine.fold_cons, step, Bool.false_eq_true, ↓reduceIte] using ih

omit [Fintype D] in
theorem find_flag_false_of_typedFind_none (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (default : D) (decider : Bits → Bool) (q : Input Γ s) (selected : List (Fin q.declarations.length → D))
    (h : OutsideWitnessMachine.typedFind Γ domain label d default decider q selected = none) :
    (OutsideWitnessMachine.find Γ domain label d default decider
      (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q)).1 = false := by
  unfold OutsideWitnessMachine.typedFind NumberedWitnessMachine.decodeResult at h
  cases hf : (OutsideWitnessMachine.find Γ domain label d default decider
      (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q)).1
  · rfl
  · simp [hf] at h

omit [Fintype D] in
theorem find_eq_of_typedFind_some (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (default : D) (decider : Bits → Bool) (q : Input Γ s) (selected : List (Fin q.declarations.length → D))
    (φ : Fin q.declarations.length → D)
    (h : OutsideWitnessMachine.typedFind Γ domain label d default decider q selected = some φ) :
    OutsideWitnessMachine.find Γ domain label d default decider
      (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q) = (true, List.ofFn φ) := by
  have hf : (OutsideWitnessMachine.find Γ domain label d default decider
      (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q)).1 = true := by
    unfold OutsideWitnessMachine.typedFind NumberedWitnessMachine.decodeResult at h
    cases hf : (OutsideWitnessMachine.find Γ domain label d default decider
        (selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q)).1
    · simp [hf] at h
    · rfl
  exact NumberedWitnessMachine.ofFn_of_decodeResult_some default _ _
    (OutsideWitnessMachine.find_length_of_success Γ domain label d default decider _ hf) φ h

omit [Fintype D] in
theorem fold_selected (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (default : D) (decider : Bits → Bool) (q : Input Γ s) (xs : List Unit)
    (selected : List (Fin q.declarations.length → D)) :
    (FoldMachine.fold (step Γ domain label d default decider) xs
      (true, selected.map List.ofFn, BinaryInput.Unbounded.eraseInput q)).2.1 =
      (solutionBasisSearchAux (OutsideWitnessMachine.typedFind Γ domain label d default decider q) xs.length selected).assignments.map
        List.ofFn := by
  induction xs generalizing selected with
  | nil => rfl
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    cases ht : OutsideWitnessMachine.typedFind Γ domain label d default decider q selected with
    | none =>
      have hf := find_flag_false_of_typedFind_none Γ domain label default decider q selected ht
      simp only [step, ↓reduceIte, hf, Bool.false_eq_true, fold_inactive,
        List.length_cons, solutionBasisSearchAux, ht]
    | some φ =>
      have hf := find_eq_of_typedFind_some Γ domain label default decider q selected φ ht
      simpa only [step, ↓reduceIte, hf, List.length_cons, solutionBasisSearchAux, ht, List.map_cons] using ih (φ::selected)

omit [Fintype D] in
theorem run_exact (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (default : D) (decider : Bits → Bool) (q : Input Γ s) :
    run Γ domain label d default decider (BinaryInput.Unbounded.eraseInput q) =
      (solutionBasisSearch (finiteMonomials q.declarations.length d).length
        (OutsideWitnessMachine.typedFind Γ domain label d default decider q)).assignments.map List.ofFn := by
  have hd : q.declarations = List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hlen : (TaylorNumericalBasisMachine.monomialUnits d (BinaryInput.Unbounded.eraseInput q).1).length =
      (finiteMonomials q.declarations.length d).length := by
    change (TaylorNumericalBasisMachine.monomialUnits d q.declarations).length = _
    conv_lhs => rw [hd]
    rw [TaylorNumericalBasisMachine.monomialUnits_replicate, List.length_replicate]
  unfold run
  have h := fold_selected (d := d) Γ domain label default decider q
    (TaylorNumericalBasisMachine.monomialUnits d (BinaryInput.Unbounded.eraseInput q).1) []
  simpa only [List.map_nil, hlen, solutionBasisSearch] using h

theorem run_spec [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ s) :
    ∃ selected : List (Fin q.declarations.length → D),
      run Γ domain label d default decider (BinaryInput.Unbounded.eraseInput q) = selected.map List.ofFn ∧
      (∀ φ ∈ selected, φ ∈ q.instance.Solutions) ∧
      LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d label (selected.get i)) ∧
      Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d label (selected.get i))) =
        numericalSpan d label q.instance.Solutions ∧
      selected.length ≤ (q.declarations.length+d).choose d := by
  let finder := OutsideWitnessMachine.typedFind Γ domain label d default decider q
  let selected := (solutionBasisSearch (finiteMonomials q.declarations.length d).length finder).assignments
  have hfind := OutsideWitnessMachine.typedFind_correct (d := d) Γ domain label hΓ default decider hdecider q
  have hcorrect := solutionBasisSearch_correct (finiteMonomialEvaluation d label) q.instance.Solutions finder hfind
  have hspan := solutionBasisSearch_span (finiteMonomialEvaluation d label) q.instance.Solutions finder hfind
  refine ⟨selected, run_exact Γ domain label default decider q, hcorrect.1, ?_, ?_, ?_⟩
  · have hind := hcorrect.2.1.map' (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap
      (LinearMap.ker_eq_bot.mpr (finiteNumericalCoordinatesEquiv q.declarations.length d).injective)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, coordinates_finiteMonomialEvaluation, selected] using hind
  · rw [selectedEvaluationSpan_eq_span_range] at hspan
    have hm := congrArg (fun U : Submodule ℚ (Row (finiteMonomials q.declarations.length d).length) =>
      U.map (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap) hspan
    dsimp only at hm
    rw [Submodule.map_span, solutionEvaluationSpace, Submodule.map_span, ← Set.range_comp, Set.image_image] at hm
    simpa only [Function.comp_def, LinearEquiv.coe_coe, coordinates_finiteMonomialEvaluation, numericalSpan, selected] using hm
  · rw [← finiteMonomials_length]
    exact solutionBasisSearch_length_le (finiteMonomialEvaluation d label) q.instance.Solutions finder hfind

end ImpDichotomy.Complexity.SolutionBasisIterationMachine

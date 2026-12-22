import ImpDichotomy.Complexity.MachineTaylorBasisBinary

/-! # Actual external binary numerical-evaluation basis output -/

namespace ImpDichotomy.Complexity.TaylorEvaluationBinaryMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d : ℕ}

noncomputable def rawBasis (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (raw : BinaryInput.Unbounded.InputData) : List RowInsertionMachine.PivotData :=
  TaylorNumericalBasisMachine.evaluationBasis domain label d (PinnedSolverMachine.solve Γ domain decider)
    (TaylorBasisBinaryMachine.prepare raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding RowInsertionMachine.basisEncoding
      (rawBasis Γ domain label d decider) :=
  MachineComposition.comp TaylorBasisBinaryMachine.prepareComputableInPolyTime
    (TaylorNumericalBasisMachine.evaluationComputableInPolyTime domain label d UnboundedParserMachine.inputEncoding
      (PinnedSolverMachine.solve Γ domain decider) (PinnedSolverMachine.computableInPolyTime Γ domain decider htime))

noncomputable def basis (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (bits : Bits) : List RowInsertionMachine.PivotData :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawBasis Γ domain label d decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], [])))
  else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding RowInsertionMachine.basisEncoding (basis Γ domain label d decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have hp := MachineComposition.comp hd (rawComputableInPolyTime Γ domain label d decider htime)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding RowInsertionMachine.basisEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hp
    (constantEncodedComputableInPolyTime bitsEncoding RowInsertionMachine.basisEncoding [])

omit [Fintype D] in
theorem basis_malformed (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (decider : Bits → Bool) (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits = none) :
    basis Γ domain label d decider bits = [] := by
  rw [basis, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem encode_basis_spec [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k)
    (label : D → ℚ) (hΓ : HasTaylor Γ) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
      basis Γ domain label d decider ((BinaryInput.inputCodec Γ d).encode q) = RowInsertionMachine.canonicalBasis bs ∧
      Echelon bs ∧
      pivotSpan bs = (numericalSpan d label q.instance.Solutions).comap
        (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap ∧
      bs.length ≤ (q.declarations.length+d).choose d := by
  rw [basis, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase, PrefixCodec.decode_encode, Option.getD_some]
  let solver := PinnedSolverMachine.solve Γ domain decider
  let oracle := fun pins : List (Fin q.declarations.length × D) =>
    solver (pins.map (fun p => (p.1.val, p.2)), BinaryInput.Unbounded.eraseInput q)
  have horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable q.instance pins :=
    PinnedSolverMachine.solve_correct domain decider hdecider q
  have hd : q.declarations = List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : TaylorBasisBinaryMachine.prepare (BinaryInput.Unbounded.eraseInput q) =
      (List.replicate q.declarations.length (), BinaryInput.Unbounded.eraseInput q) := Prod.ext hd rfl
  unfold rawBasis
  rw [hp]
  exact TaylorNumericalBasisMachine.evaluationBasis_spec domain hΓ label q.instance solver oracle
    (BinaryInput.Unbounded.eraseInput q) horacle (fun _ => rfl)

theorem exists_evaluation_basis_program_of_singletonCSP_inP (Γ : Language D) (domain : D ≃ Fin k)
    (label : D → ℚ) (hΓ : HasTaylor Γ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃ program : Bits → List RowInsertionMachine.PivotData,
      Nonempty (TM2ComputableInPolyTime bitsEncoding RowInsertionMachine.basisEncoding program) ∧
      ∀ q : Input Γ d,
        ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
          program ((BinaryInput.inputCodec Γ d).encode q) = RowInsertionMachine.canonicalBasis bs ∧
          Echelon bs ∧
          pivotSpan bs = (numericalSpan d label q.instance.Solutions).comap
            (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap ∧
          bs.length ≤ (q.declarations.length+d).choose d := by
  classical
  obtain ⟨decider, ⟨htime⟩, hdecider⟩ := hCSP
  exact ⟨basis Γ domain label d decider, ⟨computableInPolyTime Γ domain label d decider htime⟩,
    encode_basis_spec Γ domain label hΓ decider hdecider⟩

end ImpDichotomy.Complexity.TaylorEvaluationBinaryMachine

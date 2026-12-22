import ImpDichotomy.Complexity.SolutionBasisIterationCorrectness
import ImpDichotomy.Complexity.MachineTaylorBinary

/-! # Actual external binary output of spanning solution points

For a fixed nonempty Taylor domain, the program outputs actual assignments,
not arbitrary rational basis vectors. Their degree-bounded evaluation vectors
are independent, span the complete numerical solution space, and number at
most the binomial monomial count. The genuine singleton-CSP InP source is
explicit. Malformed words return the empty list.
-/

namespace ImpDichotomy.Complexity.TaylorSolutionBasisBinaryMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k d : ℕ}

noncomputable def run (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    SolutionBasisIterationMachine.run Γ domain label d default decider
      ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], [])))
  else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D))
      (run Γ domain label d default decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have hr := MachineComposition.comp hd (SolutionBasisIterationMachine.computableInPolyTime Γ domain label d default decider htime)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding OutsideKernelScanMachine.selectedEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hr
    (constantEncodedComputableInPolyTime bitsEncoding OutsideKernelScanMachine.selectedEncoding [])

omit [Fintype D] in
theorem run_malformed (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (default : D) (decider : Bits → Bool) (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits = none) :
    run Γ domain label d default decider bits = [] := by
  rw [run, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem encode_spec [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (default : D) (decider : Bits → Bool)
    (hdecider : ∀ bits, decider bits = true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃ selected : List (Fin q.declarations.length → D),
      run Γ domain label d default decider ((BinaryInput.inputCodec Γ d).encode q) = selected.map List.ofFn ∧
      (∀ φ ∈ selected, φ ∈ q.instance.Solutions) ∧
      LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d label (selected.get i)) ∧
      Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d label (selected.get i))) =
        numericalSpan d label q.instance.Solutions ∧
      selected.length ≤ (q.declarations.length+d).choose d := by
  rw [run, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase, PrefixCodec.decode_encode, Option.getD_some]
  exact SolutionBasisIterationMachine.run_spec Γ domain label hΓ default decider hdecider q

theorem exists_solution_basis_program_of_singletonCSP_inP [Nonempty D] (Γ : Language D)
    (domain : D ≃ Fin k) (label : D → ℚ) (hΓ : HasTaylor Γ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃ program : Bits → List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) program) ∧
      ∀ q : Input Γ d,
        ∃ selected : List (Fin q.declarations.length → D),
          program ((BinaryInput.inputCodec Γ d).encode q) = selected.map List.ofFn ∧
          (∀ φ ∈ selected, φ ∈ q.instance.Solutions) ∧
          LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d label (selected.get i)) ∧
          Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d label (selected.get i))) =
            numericalSpan d label q.instance.Solutions ∧
          selected.length ≤ (q.declarations.length+d).choose d := by
  classical
  obtain ⟨decider, ⟨htime⟩, hdecider⟩ := hCSP
  let default : D := Classical.choice inferInstance
  exact ⟨run Γ domain label d default decider, ⟨computableInPolyTime Γ domain label d default decider htime⟩,
    encode_spec Γ domain label hΓ default decider hdecider⟩

end ImpDichotomy.Complexity.TaylorSolutionBasisBinaryMachine

import ImpDichotomy.Complexity.TaylorCSPTractability
import ImpDichotomy.Complexity.SpanConditionBasisOutputs

/-!
# Unconditional positive-branch output programs

The finite span condition gives actual polynomial-time binary programs
for spanning original solutions, an evaluation-space basis, and a basis
of all degree-bounded ideal elements. The Taylor-CSP programs used in the
construction are supplied by the proved machine tractability theorem.
No CSP solver or external theorem is assumed in these endpoints.
-/

namespace ImpDichotomy.Complexity.PaperBasisOutputs

open Turing Computability Algorithm Reconstruction LinearAlgebra
open SpanConditionBasisOutputs

variable {D : Type} [Fintype D] {d : ℕ}

theorem solution_basis_program (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) program) ∧
      SpanConditionSolutionBasis.PointBasisSpec Γ label d program :=
  SpanConditionSolutionBasis.exists_solution_basis_program_of_taylorCSP_inP Γ label hspan
    TaylorCSPTractability.taylorCSPTractable

theorem evaluation_basis_program (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List (List RationalCoefficient),
      Nonempty (TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding program) ∧
      EvaluationBasisSpec Γ label d program :=
  SpanConditionBasisOutputs.exists_evaluation_basis_program_of_taylorCSP_inP Γ label hspan
    TaylorCSPTractability.taylorCSPTractable

theorem ideal_basis_program (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding program) ∧
      IdealBasisSpec Γ label d program :=
  SpanConditionBasisOutputs.exists_ideal_basis_program_of_taylorCSP_inP Γ label hspan
    TaylorCSPTractability.taylorCSPTractable

theorem generated_ideal_basis_program [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label)
    (hspan : SpanCondition Γ d label) :
    ∃ program : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding program) ∧
      GeneratedIdealBasisSpec Γ label d program :=
  SpanConditionBasisOutputs.exists_generated_ideal_basis_program_of_taylorCSP_inP Γ label hlabel hspan
    TaylorCSPTractability.taylorCSPTractable

omit [Fintype D] in
theorem solution_output_length_le {Γ : Language D} {label : D → ℚ} {program : Bits → List (List D)}
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d program) (q : Input Γ d) :
    (program ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d := by
  obtain ⟨selected,houtput,_,_,_,hlen⟩ := hspec q
  rw [houtput,List.length_map]
  exact hlen

omit [Fintype D] in
theorem evaluation_output_length_le {Γ : Language D} {label : D → ℚ}
    {program : Bits → List (List RationalCoefficient)} (hspec : EvaluationBasisSpec Γ label d program)
    (q : Input Γ d) :
    (program ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d := by
  obtain ⟨selected,houtput,_,_,_,hlen⟩ := hspec q
  rw [houtput,List.length_map,List.length_map]
  exact hlen

omit [Fintype D] in
theorem ideal_output_length_le {Γ : Language D} {label : D → ℚ}
    {program : Bits → List (List SparseQueryMachine.TermData)} (hspec : IdealBasisSpec Γ label d program)
    (q : Input Γ d) :
    (program ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d := by
  obtain ⟨bs,houtput,_,_,hlen⟩ := hspec q
  rw [houtput,List.length_map]
  exact hlen

theorem generated_ideal_output_length_le [DecidableEq D] {Γ : Language D} {label : D → ℚ}
    {program : Bits → List (List SparseQueryMachine.TermData)} (hspec : GeneratedIdealBasisSpec Γ label d program)
    (q : Input Γ d) :
    (program ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d := by
  obtain ⟨bs,houtput,_,_,hlen⟩ := hspec q
  rw [houtput,List.length_map]
  exact hlen

theorem positive_output_programs [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label)
    (hspan : SpanCondition Γ d label) :
    ∃ (points : Bits → List (List D))
      (evaluations : Bits → List (List RationalCoefficient))
      (polynomials : Bits → List (List SparseQueryMachine.TermData)),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) ∧
      Nonempty (TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding evaluations) ∧
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding polynomials) ∧
      SpanConditionSolutionBasis.PointBasisSpec Γ label d points ∧
      EvaluationBasisSpec Γ label d evaluations ∧
      GeneratedIdealBasisSpec Γ label d polynomials ∧
      ∀ q : Input Γ d,
        (points ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d ∧
        (evaluations ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d ∧
        (polynomials ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := solution_basis_program Γ label hspan
  let evaluations := PointBasisOutputMachine.vectors Γ label d points
  let polynomials := PointBasisOutputMachine.polynomials Γ label d points
  have heval : EvaluationBasisSpec Γ label d evaluations := vectors_spec Γ label points hspec
  have hideal : IdealBasisSpec Γ label d polynomials := ideal_spec Γ label points hspec
  have hgenerated := hideal.generated hlabel
  refine ⟨points,evaluations,polynomials,⟨htime⟩,
    ⟨PointBasisOutputMachine.vectorsComputableInPolyTime Γ label d points htime⟩,
    ⟨PointBasisOutputMachine.polynomialsComputableInPolyTime Γ label d points htime⟩,
    hspec,heval,hgenerated,?_⟩
  intro q
  exact ⟨solution_output_length_le hspec q,evaluation_output_length_le heval q,
    generated_ideal_output_length_le hgenerated q⟩

theorem output_programs_below_threshold [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label)
    (hdegree : (d : WithTop ℕ) < degreeThreshold Γ label) :
    ∃ (points : Bits → List (List D))
      (evaluations : Bits → List (List RationalCoefficient))
      (polynomials : Bits → List (List SparseQueryMachine.TermData)),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) ∧
      Nonempty (TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding evaluations) ∧
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding polynomials) ∧
      SpanConditionSolutionBasis.PointBasisSpec Γ label d points ∧
      EvaluationBasisSpec Γ label d evaluations ∧
      GeneratedIdealBasisSpec Γ label d polynomials ∧
      ∀ q : Input Γ d,
        (points ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d ∧
        (evaluations ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d ∧
        (polynomials ((BinaryInput.inputCodec Γ d).encode q)).length ≤ (q.declarations.length+d).choose d :=
  positive_output_programs Γ label hlabel ((spanCondition_iff_lt_degreeThreshold Γ label d).mpr hdegree)

end ImpDichotomy.Complexity.PaperBasisOutputs

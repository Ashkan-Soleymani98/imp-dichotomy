import ImpDichotomy.Complexity.MachinePointBasisOutputs

/-! # Actual auxiliary basis outputs under the full finite-span condition

The fixed-family point program supplies complete actual solution points.
Checked binary evaluation gives a numerical basis. A checked rational kernel
and sparse polynomial writer give a basis of all degree-bounded ideal elements.
Only genuine Taylor-CSP tractability remains as the external source interface.
-/

namespace ImpDichotomy.Complexity.SpanConditionBasisOutputs

open Turing Computability Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {d : ℕ}

def EvaluationBasisSpec (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → List (List RationalCoefficient)) : Prop :=
  ∀ q : Input Γ d, ∃ selected : List (Fin q.declarations.length → D),
    program ((BinaryInput.inputCodec Γ d).encode q) =
      (selected.map (finiteMonomialEvaluation d label)).map RationalRowMachine.canonicalRow ∧
    (∀ φ ∈ selected, φ ∈ q.instance.Solutions) ∧
    LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d label (selected.get i)) ∧
    Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d label (selected.get i))) =
      numericalSpan d label q.instance.Solutions ∧
    selected.length ≤ (q.declarations.length+d).choose d

def IdealBasisSpec (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → List (List SparseQueryMachine.TermData)) : Prop :=
  ∀ q : Input Γ d, ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
    program ((BinaryInput.inputCodec Γ d).encode q) =
      bs.map (fun b => TaylorIdealPolynomialMachine.erasePolynomial (coefficientQuery b.row)) ∧
    LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) ∧
    (∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
        f.totalDegree ≤ d ∧ f ∈ q.instance.vanishingIdeal label) ∧
    bs.length ≤ (q.declarations.length+d).choose d

def GeneratedIdealBasisSpec [DecidableEq D] (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → List (List SparseQueryMachine.TermData)) : Prop :=
  ∀ q : Input Γ d, ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
    program ((BinaryInput.inputCodec Γ d).encode q) =
      bs.map (fun b => TaylorIdealPolynomialMachine.erasePolynomial (coefficientQuery b.row)) ∧
    LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) ∧
    (∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
        f.totalDegree ≤ d ∧ f ∈ q.instance.generatedIdeal label) ∧
    bs.length ≤ (q.declarations.length+d).choose d

theorem vectors_spec (Γ : Language D) (label : D → ℚ) (points : Bits → List (List D))
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d points) :
    EvaluationBasisSpec Γ label d (PointBasisOutputMachine.vectors Γ label d points) := by
  intro q
  obtain ⟨selected,hpoints,hsol,hind,hspan,hlen⟩ := hspec q
  refine ⟨selected,?_,hsol,hind,hspan,hlen⟩
  rw [PointBasisOutputMachine.vectors, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  exact PointBasisOutputMachine.rawVectors_encode label points q selected hpoints

theorem ideal_spec (Γ : Language D) (label : D → ℚ) (points : Bits → List (List D))
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d points) :
    IdealBasisSpec Γ label d (PointBasisOutputMachine.polynomials Γ label d points) :=
  PointBasisOutputMachine.polynomials_spec label points hspec

theorem IdealBasisSpec.generated [DecidableEq D] [Nonempty D] {Γ : Language D} {label : D → ℚ}
    {program : Bits → List (List SparseQueryMachine.TermData)} (hspec : IdealBasisSpec Γ label d program)
    (hlabel : Function.Injective label) : GeneratedIdealBasisSpec Γ label d program := by
  intro q
  obtain ⟨bs,hout,hind,hspan,hlen⟩ := hspec q
  refine ⟨bs,hout,hind,?_,hlen⟩
  intro f
  rw [hspan, generatedIdeal_eq_vanishingIdeal q.instance label hlabel]

theorem exists_evaluation_basis_program_of_restricted_singletonCSPs (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (A : Finset D), IsTaylorSubdomain Γ A →
      InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A)))) :
    ∃ program : Bits → List (List RationalCoefficient),
      Nonempty (TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding program) ∧
      EvaluationBasisSpec Γ label d program := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_restricted_singletonCSPs Γ label hspan hCSP
  exact ⟨PointBasisOutputMachine.vectors Γ label d points,
    ⟨PointBasisOutputMachine.vectorsComputableInPolyTime Γ label d points htime⟩, vectors_spec Γ label points hspec⟩

theorem exists_ideal_basis_program_of_restricted_singletonCSPs (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (A : Finset D), IsTaylorSubdomain Γ A →
      InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A)))) :
    ∃ program : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding program) ∧
      IdealBasisSpec Γ label d program := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_restricted_singletonCSPs Γ label hspan hCSP
  exact ⟨PointBasisOutputMachine.polynomials Γ label d points,
    ⟨PointBasisOutputMachine.polynomialsComputableInPolyTime Γ label d points htime⟩, ideal_spec Γ label points hspec⟩

theorem exists_evaluation_basis_program_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ program : Bits → List (List RationalCoefficient),
      Nonempty (TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding program) ∧
      EvaluationBasisSpec Γ label d program := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨PointBasisOutputMachine.vectors Γ label d points,
    ⟨PointBasisOutputMachine.vectorsComputableInPolyTime Γ label d points htime⟩, vectors_spec Γ label points hspec⟩

theorem exists_ideal_basis_program_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ program : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding program) ∧
      IdealBasisSpec Γ label d program := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨PointBasisOutputMachine.polynomials Γ label d points,
    ⟨PointBasisOutputMachine.polynomialsComputableInPolyTime Γ label d points htime⟩, ideal_spec Γ label points hspec⟩

theorem exists_generated_ideal_basis_program_of_taylorCSP_inP [DecidableEq D] [Nonempty D] (Γ : Language D) (label : D → ℚ)
    (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ program : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding program) ∧
      GeneratedIdealBasisSpec Γ label d program := by
  obtain ⟨program,htime,hspec⟩ := exists_ideal_basis_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨program,htime,hspec.generated hlabel⟩

end ImpDichotomy.Complexity.SpanConditionBasisOutputs

import ImpDichotomy.Complexity.MachineFixedDegreeNormalForm
import ImpDichotomy.Complexity.NormalFormIdealRows
import ImpDichotomy.Complexity.GroebnerMembershipComplexity
import ImpDichotomy.Complexity.TaylorCSPTractability

/-! # Polynomial binary-time normal forms for the original ideal

This implements normal forms as discussed in Sections 1.1 and 7. The output is the
unique standard-monomial representative of every input polynomial, even
when ideal membership fails. The fixed degree bound is retained.
-/

namespace ImpDichotomy.Complexity.PolynomialNormalFormOutputs

open Turing Computability MachineComposition Algorithm LinearAlgebra Reconstruction
open MonomialMatrixMachine SparseCoefficientMachine

variable {D : Type} [Fintype D] {d : ℕ}

def NormalFormSpec (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → PolynomialData) : Prop :=
  ∀ q : Input Γ d, ∃ r : SparsePolynomial (Fin q.declarations.length) d,
    program ((BinaryInput.inputCodec Γ d).encode q) = TaylorIdealPolynomialMachine.erasePolynomial r ∧
    q.polynomial.toMvPolynomial - r.toMvPolynomial ∈ q.instance.vanishingIdeal label ∧
    (∀ α ∈ r.toMvPolynomial.support,
      ¬ Groebner.initialExponent MonomialOrder.degLex (q.instance.vanishingIdeal label) α) ∧
    ∀ s : MvPolynomial (Fin q.declarations.length) ℚ,
      q.polynomial.toMvPolynomial - s ∈ q.instance.vanishingIdeal label →
      (∀ α ∈ s.support,
        ¬ Groebner.initialExponent MonomialOrder.degLex (q.instance.vanishingIdeal label) α) →
      s = r.toMvPolynomial

def GeneratedNormalFormSpec [DecidableEq D] (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → PolynomialData) : Prop :=
  ∀ q : Input Γ d, ∃ r : SparsePolynomial (Fin q.declarations.length) d,
    program ((BinaryInput.inputCodec Γ d).encode q) = TaylorIdealPolynomialMachine.erasePolynomial r ∧
    q.polynomial.toMvPolynomial - r.toMvPolynomial ∈ q.instance.generatedIdeal label ∧
    (∀ α ∈ r.toMvPolynomial.support,
      ¬ Groebner.initialExponent MonomialOrder.degLex (q.instance.generatedIdeal label) α) ∧
    ∀ s : MvPolynomial (Fin q.declarations.length) ℚ,
      q.polynomial.toMvPolynomial - s ∈ q.instance.generatedIdeal label →
      (∀ α ∈ s.support,
        ¬ Groebner.initialExponent MonomialOrder.degLex (q.instance.generatedIdeal label) α) →
      s = r.toMvPolynomial

def argument (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) :
    (List Unit × MatrixData) × PolynomialData :=
  (SpanConditionGroebnerOutputs.sourceInput label d points bits, GroebnerMembershipComplexity.queryTerms bits)

noncomputable def argumentComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding FixedDegreeNormalFormMachine.encoding (argument label d points) :=
  fanoutComputableInPolyTime false
    (SpanConditionGroebnerOutputs.sourceInputComputableInPolyTime label d points htime)
    GroebnerMembershipComplexity.queryTermsComputableInPolyTime

def program (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : PolynomialData :=
  if InputValidationMachine.bitsCheck Γ d bits then
    FixedDegreeNormalFormMachine.convert d (argument label d points bits) else []

noncomputable def computableInPolyTime (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding polynomialEncoding (program Γ label d points) := by
  have hy := MachineComposition.comp (argumentComputableInPolyTime label d points htime)
    (FixedDegreeNormalFormMachine.computableInPolyTime d)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding polynomialEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hy
    (constantEncodedComputableInPolyTime bitsEncoding polynomialEncoding [])

theorem NormalFormSpec.generated [DecidableEq D] [Nonempty D] {Γ : Language D} {label : D → ℚ}
    {program : Bits → PolynomialData} (hspec : NormalFormSpec Γ label d program)
    (hlabel : Function.Injective label) : GeneratedNormalFormSpec Γ label d program := by
  intro q
  rw [generatedIdeal_eq_vanishingIdeal q.instance label hlabel]
  exact hspec q

theorem program_spec (Γ : Language D) (label : D → ℚ) (points : Bits → List (List D))
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d points) :
    NormalFormSpec Γ label d (program Γ label d points) := by
  intro q
  obtain ⟨rows,hrows,hspan⟩ := SpanConditionGroebnerOutputs.sourceInput_spec Γ label points hspec q
  obtain ⟨r,hout,hnormal,hunique⟩ := FixedDegreeNormalFormMachine.conversion_spec
    (q.instance.vanishingIdeal label) rows hspan q.polynomial
  refine ⟨r,?_,hnormal.1,hnormal.2,hunique⟩
  rw [program,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true,argument]
  rw [hrows,GroebnerMembershipComplexity.queryTerms_encode]
  exact hout

theorem exists_program (Γ : Language D) (label : D → ℚ) (hspan : SpanCondition Γ d label) :
    ∃ normalForm : Bits → PolynomialData,
      PolynomialTime bitsEncoding polynomialEncoding normalForm ∧ NormalFormSpec Γ label d normalForm := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_taylorCSP_inP
    Γ label hspan TaylorCSPTractability.taylorCSPTractable
  exact ⟨program Γ label d points,⟨computableInPolyTime Γ label d points htime⟩,
    program_spec Γ label points hspec⟩

theorem exists_generated_program [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label) :
    ∃ normalForm : Bits → PolynomialData,
      PolynomialTime bitsEncoding polynomialEncoding normalForm ∧ GeneratedNormalFormSpec Γ label d normalForm := by
  obtain ⟨normalForm,htime,hspec⟩ := exists_program Γ label hspan
  exact ⟨normalForm,htime,hspec.generated hlabel⟩

end ImpDichotomy.Complexity.PolynomialNormalFormOutputs

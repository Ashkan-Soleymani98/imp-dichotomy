import ImpDichotomy.Complexity.MachineFixedDegreeGroebner
import ImpDichotomy.Complexity.SpanConditionBasisOutputs

/-! # Actual truncated Gröbner outputs under the finite-span condition

The point program supplies the exact ideal-space coefficient rows. The
checked grlex conversion returns the truncation of the full ideal's finite
reduced Gröbner basis. All variable-input transformations have actual TM2
certificates; genuine Taylor-CSP tractability is the sole source interface.
-/

namespace ImpDichotomy.Complexity.SpanConditionGroebnerOutputs

open Turing Computability MachineComposition Algorithm LinearAlgebra Reconstruction

variable {D : Type} [Fintype D] {d : ℕ}

def TruncatedGroebnerSpec (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → List (List SparseQueryMachine.TermData)) : Prop :=
  ∀ q : Input Γ d, ∃ selected : List (SparsePolynomial (Fin q.declarations.length) d),
    program ((BinaryInput.inputCodec Γ d).encode q)=selected.map TaylorIdealPolynomialMachine.erasePolynomial ∧
    selected.length≤(q.declarations.length+d).choose d ∧
    ∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ selected.map SparsePolynomial.toMvPolynomial ↔
        f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex (q.instance.vanishingIdeal label) ∧ f.totalDegree≤d

def GeneratedTruncatedGroebnerSpec [DecidableEq D] (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (program : Bits → List (List SparseQueryMachine.TermData)) : Prop :=
  ∀ q : Input Γ d, ∃ selected : List (SparsePolynomial (Fin q.declarations.length) d),
    program ((BinaryInput.inputCodec Γ d).encode q)=selected.map TaylorIdealPolynomialMachine.erasePolynomial ∧
    selected.length≤(q.declarations.length+d).choose d ∧
    ∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ selected.map SparsePolynomial.toMvPolynomial ↔
        f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex (q.instance.generatedIdeal label) ∧ f.totalDegree≤d

def sourceInput (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) :
    List Unit × List (List RationalCoefficient) :=
  (PointBasisOutputMachine.declarations bits,(PointBasisOutputMachine.idealRows label d points bits).map Prod.snd)

noncomputable def sourceInputComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding KernelBasisMachine.encoding (sourceInput label d points) := by
  have hs := encodedListMapComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding Prod.snd
    (productSecondTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hr := MachineComposition.comp (PointBasisOutputMachine.idealRowsComputableInPolyTime label d points htime) hs
  exact fanoutComputableInPolyTime false PointBasisOutputMachine.declarationsComputableInPolyTime hr

def rawProgram (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List (List SparseQueryMachine.TermData) :=
  FixedDegreeGroebnerMachine.convert d (sourceInput label d points bits)

noncomputable def rawProgramComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding (rawProgram label d points) :=
  MachineComposition.comp (sourceInputComputableInPolyTime label d points htime) (FixedDegreeGroebnerMachine.computableInPolyTime d)

def program (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List (List SparseQueryMachine.TermData) :=
  if InputValidationMachine.bitsCheck Γ d bits then rawProgram label d points bits else []

noncomputable def computableInPolyTime (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding (program Γ label d points) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) (rawProgramComputableInPolyTime label d points htime)
    (constantEncodedComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding [])

theorem program_spec (Γ : Language D) (label : D → ℚ) (points : Bits → List (List D))
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d points) :
    TruncatedGroebnerSpec Γ label d (program Γ label d points) := by
  intro q
  obtain ⟨selected,hpoints,_,_,hspan,_⟩ := hspec q
  let rows := selected.map (finiteMonomialEvaluation d label)
  let bs := kernelBasis rows
  have hbs : PointBasisOutputMachine.idealRows label d points ((BinaryInput.inputCodec Γ d).encode q)=
      RowInsertionMachine.canonicalBasis bs := by
    rw [PointBasisOutputMachine.idealRows,PointBasisOutputMachine.kernelInput,PointBasisOutputMachine.declarations_encode,
      TaylorNumericalBasisMachine.monomialUnits_replicate,PointBasisOutputMachine.rawVectors_encode label points q selected hpoints,
      KernelBasisMachine.basis_canonical]
  have hspace : pivotSpan bs=(rowDotForm (finiteMonomials q.declarations.length d).length).orthogonal
      ((numericalSpan d label q.instance.Solutions).comap (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap) := by
    rw [kernelBasis_span]
    change (rowDotForm _).orthogonal (rowSpan rows)=_
    rw [PointBasisOutputMachine.flatSpace_of_pointSpec label q selected hspan]
  have hideal : (rowSpan (pivotRows bs)).map (coefficientPolynomialMap q.declarations.length d)=
      Groebner.truncatedIdealSpace (q.instance.vanishingIdeal label) d := by
    change (pivotSpan bs).map _=_
    rw [hspace]
    apply Submodule.ext
    intro f
    rw [mem_coefficientPolynomialMap_ideal_iff]
    change (f.totalDegree≤d ∧ ∀ φ ∈ q.instance.Solutions, evaluate label φ f=0) ↔
      f ∈ q.instance.vanishingIdeal label ∧ f.totalDegree≤d
    rw [mem_vanishingIdeal]
    exact and_comm
  obtain ⟨kept,hout,hlen,hkept⟩ := FixedDegreeGroebnerMachine.conversion_spec
    (q.instance.vanishingIdeal label) (pivotRows bs) hideal
  let polys := kept.map (fun b => orderedCoefficientQuery (orderedMonomialEquiv MonomialOrder.degLex d) b.row)
  refine ⟨polys,?_,?_,?_⟩
  · rw [program,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
    simp only [Option.isSome_some,if_true,rawProgram,sourceInput]
    rw [PointBasisOutputMachine.declarations_encode,hbs]
    have hrows : (RowInsertionMachine.canonicalBasis bs).map Prod.snd=(pivotRows bs).map RationalRowMachine.canonicalRow := by
      simp only [RowInsertionMachine.canonicalBasis,RowInsertionMachine.canonicalPivot,pivotRows,List.map_map,Function.comp_def]
    rw [hrows,hout]
    simp only [polys,List.map_map,Function.comp_def,TaylorIdealPolynomialMachine.erasePolynomial]
  · simpa only [polys,List.length_map] using hlen
  · intro f
    simpa only [polys,List.map_map,Function.comp_def] using hkept f

theorem TruncatedGroebnerSpec.generated [DecidableEq D] [Nonempty D] {Γ : Language D} {label : D → ℚ}
    {prog : Bits → List (List SparseQueryMachine.TermData)} (hspec : TruncatedGroebnerSpec Γ label d prog)
    (hlabel : Function.Injective label) : GeneratedTruncatedGroebnerSpec Γ label d prog := by
  intro q
  obtain ⟨selected,hout,hlen,hselected⟩ := hspec q
  refine ⟨selected,hout,hlen,?_⟩
  intro f
  rw [generatedIdeal_eq_vanishingIdeal q.instance label hlabel]
  exact hselected f

theorem exists_program_of_restricted_singletonCSPs (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (A : Finset D), IsTaylorSubdomain Γ A →
      InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A)))) :
    ∃ prog : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding prog) ∧
      TruncatedGroebnerSpec Γ label d prog := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_restricted_singletonCSPs Γ label hspan hCSP
  exact ⟨program Γ label d points,⟨computableInPolyTime Γ label d points htime⟩,program_spec Γ label points hspec⟩

theorem exists_program_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ prog : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding prog) ∧
      TruncatedGroebnerSpec Γ label d prog := by
  obtain ⟨points,⟨htime⟩,hspec⟩ := SpanConditionSolutionBasis.exists_solution_basis_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨program Γ label d points,⟨computableInPolyTime Γ label d points htime⟩,program_spec Γ label points hspec⟩

theorem exists_generated_program_of_taylorCSP_inP [DecidableEq D] [Nonempty D] (Γ : Language D) (label : D → ℚ)
    (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ prog : Bits → List (List SparseQueryMachine.TermData),
      Nonempty (TM2ComputableInPolyTime bitsEncoding TruncatedGroebnerMachine.outputEncoding prog) ∧
      GeneratedTruncatedGroebnerSpec Γ label d prog := by
  obtain ⟨prog,htime,hspec⟩ := exists_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨prog,htime,hspec.generated hlabel⟩

end ImpDichotomy.Complexity.SpanConditionGroebnerOutputs

import ImpDichotomy.Complexity.SpanConditionSolutionBasis

/-! # Actual numerical and sparse ideal bases from a checked point program -/

namespace ImpDichotomy.Complexity.PointBasisOutputMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {d : ℕ}

def declarations (bits : Bits) : List Unit :=
  ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))).1

noncomputable def declarationsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding UnitVectorMachine.columnsEncoding declarations := by
  have hp := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hd := MachineComposition.comp hp
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
  simpa only [Function.comp_def, id_eq, declarations] using MachineComposition.comp hd TaylorBinaryMachine.declarationAdapter

def rowInput (points : Bits → List (List D)) (bits : Bits) : List (List D) × List Unit :=
  (points bits, declarations bits)

noncomputable def rowInputComputableInPolyTime (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding (EvaluationPruningMachine.stateEncoding (D := D)) (rowInput points) :=
  fanoutComputableInPolyTime false htime declarationsComputableInPolyTime

def rawVectors (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List (List RationalCoefficient) :=
  EvaluationPruningMachine.evaluateRows label d (rowInput points bits)

noncomputable def rawVectorsComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding (rawVectors label d points) :=
  MachineComposition.comp (rowInputComputableInPolyTime points htime) (EvaluationPruningMachine.evaluateRowsComputableInPolyTime label d)

def vectors (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List (List RationalCoefficient) :=
  if InputValidationMachine.bitsCheck Γ d bits then rawVectors label d points bits else []

noncomputable def vectorsComputableInPolyTime (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding RowReductionMachine.encoding (vectors Γ label d points) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding RowReductionMachine.encoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) (rawVectorsComputableInPolyTime label d points htime)
    (constantEncodedComputableInPolyTime bitsEncoding RowReductionMachine.encoding [])

def kernelInput (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) :
    List Unit × List (List RationalCoefficient) :=
  (TaylorNumericalBasisMachine.monomialUnits d (declarations bits), rawVectors label d points bits)

noncomputable def kernelInputComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding KernelBasisMachine.encoding (kernelInput label d points) := by
  have hu := MachineComposition.comp declarationsComputableInPolyTime (TaylorNumericalBasisMachine.monomialUnitsComputableInPolyTime d)
  exact fanoutComputableInPolyTime false hu (rawVectorsComputableInPolyTime label d points htime)

def idealRows (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List RowInsertionMachine.PivotData :=
  KernelBasisMachine.basis (kernelInput label d points bits)

noncomputable def idealRowsComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding RowInsertionMachine.basisEncoding (idealRows label d points) :=
  MachineComposition.comp (kernelInputComputableInPolyTime label d points htime) KernelBasisMachine.computableInPolyTime

def rawPolynomials (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List (List SparseQueryMachine.TermData) :=
  (idealRows label d points bits).map (fun b => TaylorIdealPolynomialMachine.polynomial d (b, declarations bits))

noncomputable def rawPolynomialsComputableInPolyTime (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding (rawPolynomials label d points) := by
  have hi := idealRowsComputableInPolyTime label d points htime
  exact MachineComposition.comp (fanoutComputableInPolyTime false hi declarationsComputableInPolyTime)
    (encodedListMapWithContextComputableInPolyTime RowInsertionMachine.pivotEncoding TaylorIdealPolynomialMachine.polynomialEncoding
      UnitVectorMachine.columnsEncoding (TaylorIdealPolynomialMachine.polynomial d)
        (TaylorIdealPolynomialMachine.polynomialComputableInPolyTime d))

def polynomials (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D)) (bits : Bits) : List (List SparseQueryMachine.TermData) :=
  if InputValidationMachine.bitsCheck Γ d bits then rawPolynomials label d points bits else []

noncomputable def polynomialsComputableInPolyTime (Γ : Language D) (label : D → ℚ) (d : ℕ) (points : Bits → List (List D))
    (htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) points) :
    TM2ComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding (polynomials Γ label d points) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) (rawPolynomialsComputableInPolyTime label d points htime)
    (constantEncodedComputableInPolyTime bitsEncoding TaylorIdealPolynomialMachine.outputEncoding [])

omit [Fintype D] in
theorem declarations_encode {Γ : Language D} (q : Input Γ d) :
    declarations ((BinaryInput.inputCodec Γ d).encode q) = List.replicate q.declarations.length () := by
  simp only [declarations, BinaryInput.Unbounded.input_encode_erase, PrefixCodec.decode_encode, Option.getD_some]
  change q.declarations = _
  apply List.ext_getElem (by simp)
  intro i hi hi'
  exact Subsingleton.elim _ _

theorem rawVectors_encode {Γ : Language D} (label : D → ℚ) (points : Bits → List (List D)) (q : Input Γ d)
    (selected : List (Fin q.declarations.length → D))
    (hpoints : points ((BinaryInput.inputCodec Γ d).encode q) = selected.map List.ofFn) :
    rawVectors label d points ((BinaryInput.inputCodec Γ d).encode q) =
      (selected.map (finiteMonomialEvaluation d label)).map RationalRowMachine.canonicalRow := by
  rw [rawVectors, rowInput, hpoints, declarations_encode, EvaluationPruningMachine.evaluateRows_canonical]

theorem flatSpace_of_pointSpec {Γ : Language D} (label : D → ℚ) (q : Input Γ d)
    (selected : List (Fin q.declarations.length → D))
    (hspan : Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d label (selected.get i))) =
      numericalSpan d label q.instance.Solutions) :
    rowSpan (selected.map (finiteMonomialEvaluation d label)) =
      (numericalSpan d label q.instance.Solutions).comap (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap := by
  have hm := EvaluationPruningMachine.selectedFiniteSpan_map (d := d) label selected
  rw [EvaluationPruningMachine.numericalSpan_list_eq_range, hspan] at hm
  rw [← hm]
  exact (Submodule.comap_map_eq_of_injective
    (f := (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap)
    (finiteNumericalCoordinatesEquiv q.declarations.length d).injective _).symm

theorem polynomials_spec {Γ : Language D} (label : D → ℚ) (points : Bits → List (List D))
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d points) (q : Input Γ d) :
    ∃ bs : List (PivotRow (finiteMonomials q.declarations.length d).length),
      polynomials Γ label d points ((BinaryInput.inputCodec Γ d).encode q) =
        bs.map (fun b => TaylorIdealPolynomialMachine.erasePolynomial (coefficientQuery b.row)) ∧
      LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) ∧
      (∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
        f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
          f.totalDegree ≤ d ∧ f ∈ q.instance.vanishingIdeal label) ∧
      bs.length ≤ (q.declarations.length+d).choose d := by
  obtain ⟨selected,hpoints,_,_,hspan,_⟩ := hspec q
  let rows := selected.map (finiteMonomialEvaluation d label)
  let bs := kernelBasis rows
  have hbs : idealRows label d points ((BinaryInput.inputCodec Γ d).encode q) = RowInsertionMachine.canonicalBasis bs := by
    rw [idealRows, kernelInput, declarations_encode, TaylorNumericalBasisMachine.monomialUnits_replicate,
      rawVectors_encode label points q selected hpoints, KernelBasisMachine.basis_canonical]
  have hspace : pivotSpan bs = (rowDotForm (finiteMonomials q.declarations.length d).length).orthogonal
      ((numericalSpan d label q.instance.Solutions).comap (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap) := by
    rw [kernelBasis_span]
    change (rowDotForm _).orthogonal (rowSpan rows) = _
    rw [flatSpace_of_pointSpec label q selected hspan]
  refine ⟨bs,?_,polynomialBasis_linearIndependent bs (rowReduce_echelon _),?_,?_⟩
  · rw [polynomials, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
    simp only [Option.isSome_some, if_true]
    rw [rawPolynomials, hbs, declarations_encode]
    simp only [RowInsertionMachine.canonicalBasis, RowInsertionMachine.canonicalPivot, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro b _
    exact CoefficientPolynomialMachine.terms_canonical b.row
  · intro f
    rw [polynomialBasis_span_iff label q.instance.Solutions bs hspace f, mem_vanishingIdeal]
  · rw [← finiteMonomials_length]
    exact echelon_length_le (rowReduce_echelon _)

end ImpDichotomy.Complexity.PointBasisOutputMachine

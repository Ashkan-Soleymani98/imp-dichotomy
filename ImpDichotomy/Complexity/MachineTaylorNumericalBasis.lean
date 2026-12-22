import ImpDichotomy.Complexity.MachineTaylorIndicatorBasis
import ImpDichotomy.Complexity.MachineFiniteNumericalMatrix
import ImpDichotomy.Complexity.MachineMatrixVector
import ImpDichotomy.Algorithm.FiniteEvaluationBasis

/-! # Actual encoded numerical-evaluation and ideal coefficient bases

The full component matrix gives an indicator basis. The actual monomial
matrix maps every basis vector to numerical coordinates. Gaussian reduction
then gives an evaluation basis; its rational kernel gives ideal coefficients.
The only source interface is an actual pinned-CSP solver machine.
-/

namespace ImpDichotomy.Complexity.TaylorNumericalBasisMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D Q : Type} [Fintype D] {k n d : ℕ}

def applyRow (pair : List RationalCoefficient × List (List RationalCoefficient)) : List RationalCoefficient :=
  MatrixVectorMachine.multiply (pair.2, pair.1)

noncomputable def applyRowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RationalRowMachine.encoding RowReductionMachine.encoding)
      RationalRowMachine.encoding applyRow := by
  have hv := productFirstTotalComputableInPolyTime RationalRowMachine.encoding RowReductionMachine.encoding
  have hm := productSecondTotalComputableInPolyTime RationalRowMachine.encoding RowReductionMachine.encoding
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hv)
    MatrixVectorMachine.computableInPolyTime

noncomputable def imageRows (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (solver : List (ℕ × D) × Q → Bool) (pair : List Unit × Q) : List (List RationalCoefficient) :=
  (TaylorIndicatorBasisMachine.vectors domain d solver pair).map
    (fun v => applyRow (v, FiniteNumericalMatrixMachine.rows domain label d pair.1))

noncomputable def imageRowsComputableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) RowReductionMachine.encoding
      (imageRows domain label d solver) := by
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq
  have hm := MachineComposition.comp hd (FiniteNumericalMatrixMachine.computableInPolyTime domain label d)
  have hb := TaylorIndicatorBasisMachine.vectorsComputableInPolyTime domain d eq solver hsolver
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hm)
    (encodedListMapWithContextComputableInPolyTime RationalRowMachine.encoding RationalRowMachine.encoding
      RowReductionMachine.encoding applyRow applyRowComputableInPolyTime)

noncomputable def evaluationBasis (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (solver : List (ℕ × D) × Q → Bool) (pair : List Unit × Q) : List RowInsertionMachine.PivotData :=
  RowReductionMachine.reduce (imageRows domain label d solver pair)

noncomputable def evaluationComputableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) RowInsertionMachine.basisEncoding
      (evaluationBasis domain label d solver) :=
  MachineComposition.comp (imageRowsComputableInPolyTime domain label d eq solver hsolver) RowReductionMachine.computableInPolyTime

def monomialUnits (d : ℕ) (decls : List Unit) : List Unit :=
  (MonomialCodeMachine.codes d decls).map (fun _ => ())

noncomputable def monomialUnitsComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding UnitVectorMachine.columnsEncoding (monomialUnits d) := by
  have hm := encodedListMapComputableInPolyTime MonomialCodeMachine.wordEncoding (singletonEncoding Unit)
    (fun _ : List ℕ => ())
    (constantEncodedComputableInPolyTime MonomialCodeMachine.wordEncoding (singletonEncoding Unit) ())
  simpa only [Function.comp_def, monomialUnits] using MachineComposition.comp
    (MonomialCodeMachine.computableInPolyTime d) hm

theorem monomialUnits_replicate (n d : ℕ) :
    monomialUnits d (List.replicate n ()) = List.replicate (finiteMonomials n d).length () := by
  rw [monomialUnits, MonomialCodeMachine.codes_replicate]
  simp only [List.map_map, Function.comp_def, List.map_const']

noncomputable def idealPrepare (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (solver : List (ℕ × D) × Q → Bool) (pair : List Unit × Q) : List Unit × List (List RationalCoefficient) :=
  (monomialUnits d pair.1, imageRows domain label d solver pair)

noncomputable def idealPrepareComputableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) KernelBasisMachine.encoding
      (idealPrepare domain label d solver) := by
  have hu := MachineComposition.comp (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq)
    (monomialUnitsComputableInPolyTime d)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hu
    (imageRowsComputableInPolyTime domain label d eq solver hsolver)

noncomputable def idealBasis (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (solver : List (ℕ × D) × Q → Bool) (pair : List Unit × Q) : List RowInsertionMachine.PivotData :=
  KernelBasisMachine.basis (idealPrepare domain label d solver pair)

noncomputable def idealComputableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) RowInsertionMachine.basisEncoding
      (idealBasis domain label d solver) :=
  MachineComposition.comp (idealPrepareComputableInPolyTime domain label d eq solver hsolver) KernelBasisMachine.computableInPolyTime

omit [Fintype D] in
theorem imageRows_of_basis (domain : D ≃ Fin k) (label : D → ℚ)
    (solver : List (ℕ × D) × Q → Bool) (context : Q)
    (bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length))
    (hb : TaylorIndicatorBasisMachine.basis domain d solver (List.replicate n (), context) =
      RowInsertionMachine.canonicalBasis bs) :
    imageRows domain label d solver (List.replicate n (), context) =
      (numericalImageRows domain label bs).map RationalRowMachine.canonicalRow := by
  unfold imageRows TaylorIndicatorBasisMachine.vectors
  rw [hb, FiniteNumericalMatrixMachine.rows_ofFn]
  simp only [RowInsertionMachine.canonicalBasis, RowInsertionMachine.canonicalPivot, List.map_map,
    Function.comp_def, numericalImageRows]
  apply List.map_congr_left
  intro b _
  rw [applyRow, MatrixVectorMachine.multiply_canonical, finiteMonomialRows_mulVec]

theorem evaluationBasis_spec [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k)
    (hΓ : HasTaylor Γ) (label : D → ℚ) (P : Instance Γ (Fin n))
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins, solver (pins.map (fun p => (p.1.val, p.2)), context) = oracle pins) :
    ∃ bs : List (PivotRow (finiteMonomials n d).length),
      evaluationBasis domain label d solver (List.replicate n (), context) = RowInsertionMachine.canonicalBasis bs ∧
      Echelon bs ∧
      pivotSpan bs = (numericalSpan d label P.Solutions).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap ∧
      bs.length ≤ (n+d).choose d := by
  obtain ⟨ib, hb, hspan, _⟩ := TaylorIndicatorBasisMachine.basis_spec domain hΓ P solver oracle context horacle hmatch
  refine ⟨finiteEvaluationBasis domain label ib, ?_, rowReduce_echelon _,
    finiteEvaluationBasis_span domain label P.Solutions ib hspan, finiteEvaluationBasis_length domain label ib⟩
  rw [evaluationBasis, imageRows_of_basis domain label solver context ib hb, RowReductionMachine.reduce_canonical]
  rfl

theorem idealBasis_spec [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k)
    (hΓ : HasTaylor Γ) (label : D → ℚ) (P : Instance Γ (Fin n))
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins, solver (pins.map (fun p => (p.1.val, p.2)), context) = oracle pins) :
    ∃ bs : List (PivotRow (finiteMonomials n d).length),
      idealBasis domain label d solver (List.replicate n (), context) = RowInsertionMachine.canonicalBasis bs ∧
      Echelon bs ∧
      pivotSpan bs = (rowDotForm (finiteMonomials n d).length).orthogonal
        ((numericalSpan d label P.Solutions).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap) ∧
      bs.length ≤ (n+d).choose d := by
  obtain ⟨ib, hb, hspan, _⟩ := TaylorIndicatorBasisMachine.basis_spec domain hΓ P solver oracle context horacle hmatch
  refine ⟨finiteIdealCoefficientBasis domain label ib, ?_, rowReduce_echelon _,
    finiteIdealCoefficientBasis_span domain label P.Solutions ib hspan, ?_⟩
  · rw [idealBasis, idealPrepare, monomialUnits_replicate, imageRows_of_basis domain label solver context ib hb,
      KernelBasisMachine.basis_canonical]
    rfl
  · rw [← finiteMonomials_length]
    exact echelon_length_le (rowReduce_echelon _)

end ImpDichotomy.Complexity.TaylorNumericalBasisMachine

import ImpDichotomy.Complexity.FiniteEquationMatrixCorrectness
import ImpDichotomy.Complexity.MachineKernelBasis

/-! # Actual encoded bases of the Taylor indicator solution span

The actual column list supplies one explicit unit marker per dimension.
The component matrix and the checked rational kernel-basis program then
produce canonical pivot rows for the flattened indicator span. Empty
matrices retain their full column dimension. The pinned solver is an
explicit actual machine certificate with a stack-held context.
-/

namespace ImpDichotomy.Complexity.TaylorIndicatorBasisMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D Q : Type} [Fintype D] {k n d : ℕ}

def columnUnits (domain : D ≃ Fin k) (d : ℕ) (decls : List Unit) : List Unit :=
  (IndicatorColumnMachine.columns domain d decls).map (fun _ => ())

noncomputable def columnUnitsComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding UnitVectorMachine.columnsEncoding (columnUnits domain d) := by
  have hm := encodedListMapComputableInPolyTime IndicatorColumnMachine.columnEncoding (singletonEncoding Unit)
    (fun _ : IndicatorColumnMachine.Column => ())
    (constantEncodedComputableInPolyTime IndicatorColumnMachine.columnEncoding (singletonEncoding Unit) ())
  simpa only [Function.comp_def,columnUnits] using MachineComposition.comp
    (IndicatorColumnMachine.computableInPolyTime domain d) hm

omit [Fintype D] in
theorem columnUnits_replicate (domain : D ≃ Fin k) (n d : ℕ) :
    columnUnits domain d (List.replicate n ())=List.replicate (finiteIndicatorCoordinates (n := n) domain d).length () := by
  rw [columnUnits,IndicatorColumnMachine.columns_replicate]
  simp only [List.map_map,Function.comp_def,List.map_const']

noncomputable def prepare (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : List Unit × Q) : List Unit × List (List RationalCoefficient) :=
  (columnUnits domain d pair.1,FiniteEquationMatrixMachine.matrix domain d solver pair)

noncomputable def prepareComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) KernelBasisMachine.encoding
      (prepare domain d solver) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq)
    (columnUnitsComputableInPolyTime domain d)
  simpa only [Function.comp_def,prepare] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (FiniteEquationMatrixMachine.computableInPolyTime domain d eq solver hsolver)

noncomputable def spanning (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : List Unit × Q) : List (List RationalCoefficient) := KernelBasisMachine.spanning (prepare domain d solver pair)

noncomputable def spanningComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) RowReductionMachine.encoding
      (spanning domain d solver) :=
  MachineComposition.comp (prepareComputableInPolyTime domain d eq solver hsolver) KernelBasisMachine.spanningComputableInPolyTime

noncomputable def basis (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : List Unit × Q) : List RowInsertionMachine.PivotData := KernelBasisMachine.basis (prepare domain d solver pair)

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) RowInsertionMachine.basisEncoding
      (basis domain d solver) :=
  MachineComposition.comp (prepareComputableInPolyTime domain d eq solver hsolver) KernelBasisMachine.computableInPolyTime

noncomputable def vectors (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : List Unit × Q) : List (List RationalCoefficient) := (basis domain d solver pair).map Prod.snd

noncomputable def vectorsComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) RowReductionMachine.encoding
      (vectors domain d solver) := by
  have hm := encodedListMapComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding Prod.snd
    (productSecondTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  simpa only [Function.comp_def,vectors] using MachineComposition.comp
    (computableInPolyTime domain d eq solver hsolver) hm

omit [Fintype D] in
theorem basis_exact [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k) (P : Instance Γ (Fin n))
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins) :
    basis domain d solver (List.replicate n (),context) =
      RowInsertionMachine.canonicalBasis (kernelBasis (directGlobalRows domain d P oracle horacle)) := by
  rw [basis,prepare,columnUnits_replicate,FiniteEquationMatrixMachine.matrix_exact domain P solver oracle context horacle hmatch,
    KernelBasisMachine.basis_canonical]

omit [Fintype D] in
theorem basis_spec [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k) (hΓ : HasTaylor Γ) (P : Instance Γ (Fin n))
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins) :
    ∃ bs : List (PivotRow (finiteIndicatorCoordinates (n := n) domain d).length),
      basis domain d solver (List.replicate n (),context)=RowInsertionMachine.canonicalBasis bs ∧
      pivotSpan bs=(indicatorSpan d P.Solutions).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap ∧
      bs.length≤(finiteIndicatorCoordinates (n := n) domain d).length := by
  letI := indexedDomainFintype domain
  obtain ⟨p,hsize,hp⟩ := Nat.exists_infinite_primes (Fintype.card D+1)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,hidem,hcyc⟩ := Algebra.hasTaylor_exists_prime_cyclic_polymorphism Γ hΓ hp (by omega)
  refine ⟨kernelBasis (directGlobalRows domain d P oracle horacle),basis_exact domain P solver oracle context horacle hmatch,?_,?_⟩
  · rw [kernelBasis_span,directGlobalRows_commonKernel domain d t hcyc hidem ht P oracle horacle]
  · rw [kernelBasis_length]
    exact Nat.sub_le _ _

end ImpDichotomy.Complexity.TaylorIndicatorBasisMachine

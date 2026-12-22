import ImpDichotomy.Complexity.MachineTruncatedGroebner

/-! # Actual fixed-degree Gröbner conversion from the existing coefficient order

The binary program generates the checked complete grlex catalogue, permutes
the supplied ideal-space coefficient rows, and invokes the genuine reduced
row/filter/writer machine. The degree is fixed program data; variable counts
and every matrix entry remain encoded input data.
-/

namespace ImpDichotomy.Complexity.FixedDegreeGroebnerMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine OrderedPolynomialCoordinates

def orderedInput (d : ℕ) (pair : List Unit × MatrixData) : Catalogue × MatrixData :=
  let new := GrlexCatalogueMachine.codes d pair.1
  (new,matrix (new,(MonomialCodeMachine.codes d pair.1,pair.2)))

noncomputable def orderedInputComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime KernelBasisMachine.encoding TruncatedGroebnerMachine.encoding (orderedInput d) := by
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding RowReductionMachine.encoding
  have hr := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding RowReductionMachine.encoding
  have hn := MachineComposition.comp hd (GrlexCatalogueMachine.computableInPolyTime d)
  have ho := MachineComposition.comp hd (MonomialCodeMachine.computableInPolyTime d)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hr)) matrixComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hm

def convert (d : ℕ) (pair : List Unit × MatrixData) : List (List SparseQueryMachine.TermData) :=
  TruncatedGroebnerMachine.convert (orderedInput d pair)

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime KernelBasisMachine.encoding TruncatedGroebnerMachine.outputEncoding (convert d) :=
  MachineComposition.comp (orderedInputComputableInPolyTime d) TruncatedGroebnerMachine.computableInPolyTime

theorem polynomialMap_finiteMonomialIndex {n d : ℕ} :
    polynomialMap (finiteMonomialIndex n d).symm=coefficientPolynomialMap n d := by
  apply LinearMap.ext
  intro r
  change coefficientPolynomialMap n d (reindex (finiteMonomialIndex n d).symm r)=coefficientPolynomialMap n d r
  apply congrArg (coefficientPolynomialMap n d)
  funext j
  change r (finiteMonomialIndex n d ((finiteMonomialIndex n d).symm j))=r j
  rw [Equiv.apply_symm_apply]

theorem orderedInput_canonical {n d : ℕ} (rows : List (Row (finiteMonomials n d).length)) :
    orderedInput d (List.replicate n (),rows.map RationalRowMachine.canonicalRow)=
      (catalogue (orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d),
        (rows.map (coordinateReindex (finiteMonomialIndex n d).symm
          (orderedMonomialEquiv MonomialOrder.degLex d))).map RationalRowMachine.canonicalRow) := by
  rw [orderedInput,GrlexCatalogueMachine.codes_ofFn,CoefficientPolynomialMachine.codes_ofFn]
  apply Prod.ext
  · rfl
  · simp only [matrix,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro r _
    exact reorder_canonical (finiteMonomialIndex n d).symm (orderedMonomialEquiv MonomialOrder.degLex d) r

theorem reindexed_span {n d : ℕ} (rows : List (Row (finiteMonomials n d).length)) :
    (rowSpan (rows.map (coordinateReindex (finiteMonomialIndex n d).symm
      (orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d)))).map
      (polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d)) =
        (rowSpan rows).map (coefficientPolynomialMap n d) := by
  let e := (finiteMonomialIndex n d).symm
  let e' := orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d
  have hm : (polynomialMap e').comp (coordinateReindex e e').toLinearMap=polynomialMap e := by
    apply LinearMap.ext
    intro r
    exact polynomialMap_coordinateReindex e e' r
  change (rowSpan (rows.map (coordinateReindex e e').toLinearMap)).map (polynomialMap e') = _
  rw [rowSpan_map_linear (coordinateReindex e e').toLinearMap,← Submodule.map_comp,hm,polynomialMap_finiteMonomialIndex]

theorem conversion_spec {n d : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (rows : List (Row (finiteMonomials n d).length))
    (hspan : (rowSpan rows).map (coefficientPolynomialMap n d)=Groebner.truncatedIdealSpace I d) :
    ∃ selected : List (PivotRow (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).length),
      convert d (List.replicate n (),rows.map RationalRowMachine.canonicalRow)=
        selected.map (fun b => (orderedCoefficientQuery (orderedMonomialEquiv MonomialOrder.degLex d) b.row).terms.map IndexedPolynomialMachine.prepareTerm) ∧
      selected.length≤(n+d).choose d ∧
      ∀ f : MvPolynomial (Fin n) ℚ,
        f ∈ selected.map (fun b => (orderedCoefficientQuery (orderedMonomialEquiv MonomialOrder.degLex d) b.row).toMvPolynomial) ↔
          f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex I ∧ f.totalDegree≤d := by
  have hs := (reindexed_span rows).trans hspan
  obtain ⟨selected,hout,hlen,hspec⟩ := TruncatedGroebnerMachine.conversion_spec MonomialOrder.degLex
    (fun _ => MvPolynomial.degree_degLexDegree) (orderedMonomialEquiv MonomialOrder.degLex d)
    (orderedMonomialEquiv_strictAnti _ _) I _ hs
  refine ⟨selected,?_,?_,hspec⟩
  · rw [convert,orderedInput_canonical]
    exact hout
  · simpa only [orderedMonomials_length] using hlen

end ImpDichotomy.Complexity.FixedDegreeGroebnerMachine

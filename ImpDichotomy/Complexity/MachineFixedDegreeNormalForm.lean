import ImpDichotomy.Complexity.MachineFixedDegreeGroebner
import ImpDichotomy.Complexity.MachineSparseCoefficients
import ImpDichotomy.Complexity.MachineTaylorIdealPolynomials
import ImpDichotomy.Complexity.MachineRowNormalForm
import ImpDichotomy.Algorithm.PolynomialNormalForm

/-! # Actual fixed-degree graded-lexicographic normal forms

The machine orders every bounded monomial, computes reduced rows for the
entire truncated ideal space, and removes all pivot coefficients of the
query simultaneously. Thus every retained monomial is standard for the
full ideal, including when the query is outside that ideal.
-/

namespace ImpDichotomy.Complexity.FixedDegreeNormalFormMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine OrderedPolynomialCoordinates

def encoding := ProductMachine.encoding KernelBasisMachine.encoding polynomialEncoding
def backendEncoding := ProductMachine.encoding TruncatedGroebnerMachine.encoding polynomialEncoding

def rowArgument (pair : (Catalogue × MatrixData) × PolynomialData) :
    List RowInsertionMachine.PivotData × RowData :=
  (TruncatedGroebnerMachine.reduced pair.1, SparseCoefficientMachine.row (pair.1.1,pair.2))

noncomputable def rowArgumentComputableInPolyTime :
    TM2ComputableInPolyTime backendEncoding RowNormalFormMachine.encoding rowArgument := by
  have hp := productFirstTotalComputableInPolyTime TruncatedGroebnerMachine.encoding polynomialEncoding
  have hq := productSecondTotalComputableInPolyTime TruncatedGroebnerMachine.encoding polynomialEncoding
  have hc := MachineComposition.comp hp
    (productFirstTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)
  have hb := MachineComposition.comp hp TruncatedGroebnerMachine.reducedComputableInPolyTime
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hq)
    SparseCoefficientMachine.rowComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hr

def backend (pair : (Catalogue × MatrixData) × PolynomialData) : PolynomialData :=
  MonomialMatrixMachine.polynomial (pair.1.1,RowNormalFormMachine.normalForm (rowArgument pair))

noncomputable def backendComputableInPolyTime :
    TM2ComputableInPolyTime backendEncoding polynomialEncoding backend := by
  have hp := productFirstTotalComputableInPolyTime TruncatedGroebnerMachine.encoding polynomialEncoding
  have hc := MachineComposition.comp hp
    (productFirstTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)
  have hr := MachineComposition.comp rowArgumentComputableInPolyTime RowNormalFormMachine.computableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hr)
    MonomialMatrixMachine.polynomialComputableInPolyTime

def argument (d : ℕ) (pair : (List Unit × MatrixData) × PolynomialData) :
    (Catalogue × MatrixData) × PolynomialData :=
  (FixedDegreeGroebnerMachine.orderedInput d pair.1,pair.2)

noncomputable def argumentComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding backendEncoding (argument d) := by
  have hp := productFirstTotalComputableInPolyTime KernelBasisMachine.encoding polynomialEncoding
  have hq := productSecondTotalComputableInPolyTime KernelBasisMachine.encoding polynomialEncoding
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp hp (FixedDegreeGroebnerMachine.orderedInputComputableInPolyTime d)) hq

def convert (d : ℕ) (pair : (List Unit × MatrixData) × PolynomialData) : PolynomialData :=
  backend (argument d pair)

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding polynomialEncoding (convert d) :=
  MachineComposition.comp (argumentComputableInPolyTime d) backendComputableInPolyTime

theorem convert_canonical {n d : ℕ}
    (rows : List (Row (finiteMonomials n d).length)) (query : SparsePolynomial (Fin n) d) :
    convert d ((List.replicate n (),rows.map RationalRowMachine.canonicalRow),
      TaylorIdealPolynomialMachine.erasePolynomial query) =
      TaylorIdealPolynomialMachine.erasePolynomial
        (orderedCoefficientQuery (orderedMonomialEquiv MonomialOrder.degLex d)
          (rowNormalForm
            (reducedRowReduce (rows.map (coordinateReindex (finiteMonomialIndex n d).symm
              (orderedMonomialEquiv MonomialOrder.degLex d))))
            (coefficientVector (orderedMonomialEquiv MonomialOrder.degLex d) query.toMvPolynomial))) := by
  rw [convert,argument,FixedDegreeGroebnerMachine.orderedInput_canonical]
  simp only [backend,rowArgument,TaylorIdealPolynomialMachine.erasePolynomial]
  rw [TruncatedGroebnerMachine.reduced_canonical,SparseCoefficientMachine.row_erased,
    RowNormalFormMachine.normalForm_canonical,MonomialMatrixMachine.polynomial_canonical]
  exact (erase_orderedCoefficientQuery _ _).symm

theorem conversion_spec {n d : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (rows : List (Row (finiteMonomials n d).length))
    (hspan : (rowSpan rows).map (coefficientPolynomialMap n d) = Groebner.truncatedIdealSpace I d)
    (query : SparsePolynomial (Fin n) d) :
    ∃ r : SparsePolynomial (Fin n) d,
      convert d ((List.replicate n (),rows.map RationalRowMachine.canonicalRow),
        TaylorIdealPolynomialMachine.erasePolynomial query) = TaylorIdealPolynomialMachine.erasePolynomial r ∧
      Groebner.IsStandardNormalForm MonomialOrder.degLex I query.toMvPolynomial r.toMvPolynomial ∧
      ∀ s : MvPolynomial (Fin n) ℚ,
        query.toMvPolynomial - s ∈ I → Groebner.StandardPolynomial MonomialOrder.degLex I s →
        s = r.toMvPolynomial := by
  let e := orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d
  let reordered := rows.map (coordinateReindex (finiteMonomialIndex n d).symm e)
  let bs := reducedRowReduce reordered
  let v := coefficientVector e query.toMvPolynomial
  have hbs : Reduced bs := reducedRowReduce_reduced reordered
  have hs : (pivotSpan bs).map (polynomialMap e) = Groebner.truncatedIdealSpace I d := by
    rw [show pivotSpan bs = rowSpan reordered from reducedRowReduce_span reordered]
    exact (FixedDegreeGroebnerMachine.reindexed_span rows).trans hspan
  have hq : polynomialMap e v = query.toMvPolynomial :=
    polynomialMap_coefficientVector e query.toMvPolynomial query.totalDegree_toMvPolynomial_le
  obtain ⟨_,hmem,hstandard,hunique⟩ := Groebner.grlex_rowNormalForm_spec I bs hbs hs v query.toMvPolynomial hq
  refine ⟨orderedCoefficientQuery e (rowNormalForm bs v),convert_canonical rows query,?_,?_⟩
  · simpa only [orderedCoefficientQuery_toMvPolynomial] using And.intro hmem hstandard
  · simpa only [orderedCoefficientQuery_toMvPolynomial] using hunique

end ImpDichotomy.Complexity.FixedDegreeNormalFormMachine

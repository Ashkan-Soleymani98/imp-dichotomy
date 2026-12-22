import ImpDichotomy.Complexity.MachineGroebnerFilter
import ImpDichotomy.Algorithm.OrderedCoefficientQuery
import ImpDichotomy.Algorithm.TruncatedGroebnerSpan

/-! # Actual binary conversion of ordered ideal-space rows to a Gröbner truncation

The source contains an explicit decreasing monomial catalogue and its rational
coefficient matrix. Reduced elimination, minimal-divisor filtering and sparse
polynomial writing all have unconditional finite TM2 runtime certificates.
The mathematical contract on the catalogue and row space identifies the
result with the truncation of the full ideal's reduced Gröbner basis.
-/

namespace ImpDichotomy.Complexity.TruncatedGroebnerMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine OrderedPolynomialCoordinates

def encoding : FinEncoding (Catalogue × MatrixData) := ProductMachine.encoding catalogueEncoding RowReductionMachine.encoding
def outputEncoding := FoldMachine.listEncoding SparseQueryMachine.termsEncoding

def columns (pair : Catalogue × MatrixData) : List Unit := pair.1.map (fun _ => ())

noncomputable def columnsComputableInPolyTime : TM2ComputableInPolyTime encoding UnitVectorMachine.columnsEncoding columns := by
  have hc := productFirstTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding
  have hm := encodedListMapComputableInPolyTime wordEncoding (singletonEncoding Unit) (fun _ : Word => ())
    (constantEncodedComputableInPolyTime wordEncoding (singletonEncoding Unit) ())
  exact MachineComposition.comp hc hm

def reduced (pair : Catalogue × MatrixData) : List RowInsertionMachine.PivotData :=
  ReducedRowReductionMachine.reduce (columns pair,pair.2)

noncomputable def reducedComputableInPolyTime : TM2ComputableInPolyTime encoding RowInsertionMachine.basisEncoding reduced :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator columnsComputableInPolyTime
    (productSecondTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)) ReducedRowReductionMachine.computableInPolyTime

def retained (pair : Catalogue × MatrixData) : List RowInsertionMachine.PivotData :=
  GroebnerFilterMachine.filter (reduced pair,pair.1)

noncomputable def retainedComputableInPolyTime : TM2ComputableInPolyTime encoding RowInsertionMachine.basisEncoding retained :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator reducedComputableInPolyTime
    (productFirstTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)) GroebnerFilterMachine.computableInPolyTime

def writePivot (pair : RowInsertionMachine.PivotData × Catalogue) : List SparseQueryMachine.TermData :=
  polynomial (pair.2,pair.1.2)

noncomputable def writePivotComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.pivotEncoding catalogueEncoding)
      SparseQueryMachine.termsEncoding writePivot := by
  have hb := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding catalogueEncoding
  have hr := MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hc := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding catalogueEncoding
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hr) polynomialComputableInPolyTime

def convert (pair : Catalogue × MatrixData) : List (List SparseQueryMachine.TermData) :=
  (retained pair).map (fun b => writePivot (b,pair.1))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime encoding outputEncoding convert := by
  have hm := encodedListMapWithContextComputableInPolyTime RowInsertionMachine.pivotEncoding SparseQueryMachine.termsEncoding
    catalogueEncoding writePivot writePivotComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator retainedComputableInPolyTime
    (productFirstTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)) hm

theorem reduced_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (rows : List (Row M)) :
    reduced (catalogue e,rows.map RationalRowMachine.canonicalRow)=RowInsertionMachine.canonicalBasis (reducedRowReduce rows) := by
  rw [reduced]
  have hc : columns (catalogue e,rows.map RationalRowMachine.canonicalRow)=List.replicate M () := by
    simp only [columns,catalogue,List.map_ofFn,← List.ofFn_const]
  rw [hc,ReducedRowReductionMachine.reduce_canonical]

theorem convert_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (rows : List (Row M)) :
    convert (catalogue e,rows.map RationalRowMachine.canonicalRow)=
      (GroebnerFilterMachine.retainedPivots e (reducedRowReduce rows)).map
        (fun b => (orderedCoefficientQuery e b.row).terms.map IndexedPolynomialMachine.prepareTerm) := by
  rw [convert,retained,reduced_canonical,GroebnerFilterMachine.filter_canonical]
  simp only [RowInsertionMachine.canonicalBasis,List.map_map,Function.comp_def,writePivot,RowInsertionMachine.canonicalPivot]
  apply List.map_congr_left
  intro b _
  rw [polynomial_canonical,erase_orderedCoefficientQuery]

theorem conversion_spec {n d M : ℕ} (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree=f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (rows : List (Row M))
    (hspan : (rowSpan rows).map (polynomialMap e)=Groebner.truncatedIdealSpace I d) :
    ∃ selected : List (PivotRow M),
      convert (catalogue e,rows.map RationalRowMachine.canonicalRow)=
        selected.map (fun b => (orderedCoefficientQuery e b.row).terms.map IndexedPolynomialMachine.prepareTerm) ∧
      selected.length≤M ∧
      ∀ f : MvPolynomial (Fin n) ℚ,
        f ∈ selected.map (fun b => (orderedCoefficientQuery e b.row).toMvPolynomial) ↔
          f ∈ Groebner.reducedGroebnerSet m I ∧ f.totalDegree≤d := by
  let bs := reducedRowReduce rows
  have hbs : Reduced bs := reducedRowReduce_reduced rows
  have hs : (pivotSpan bs).map (polynomialMap e)=Groebner.truncatedIdealSpace I d := by
    rw [show pivotSpan bs=rowSpan rows from reducedRowReduce_span rows]
    exact hspan
  refine ⟨GroebnerFilterMachine.retainedPivots e bs,convert_canonical e rows,?_,?_⟩
  · exact (List.length_filter_le _ _).trans (echelon_length_le hbs.1)
  · intro f
    rw [← Groebner.retained_rows_exactly_reduced_truncation m hdegree e horder I bs hbs hs]
    constructor
    · intro h
      obtain ⟨b,hb,heq⟩ := List.mem_map.mp h
      obtain ⟨hb,hkeep⟩ := (GroebnerFilterMachine.mem_retainedPivots e bs b).mp hb
      exact ⟨b,hb,hkeep,(orderedCoefficientQuery_toMvPolynomial e b.row).symm.trans heq⟩
    · rintro ⟨b,hb,hkeep,heq⟩
      exact List.mem_map.mpr ⟨b,(GroebnerFilterMachine.mem_retainedPivots e bs b).mpr ⟨hb,hkeep⟩,
        (orderedCoefficientQuery_toMvPolynomial e b.row).trans heq⟩

end ImpDichotomy.Complexity.TruncatedGroebnerMachine

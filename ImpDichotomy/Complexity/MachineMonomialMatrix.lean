import ImpDichotomy.Complexity.MachineGrlexCatalogue
import ImpDichotomy.Complexity.MachineCoefficientPolynomial
import ImpDichotomy.Complexity.MachineListIndexOf
import ImpDichotomy.Algorithm.OrderedPolynomialCoordinates

/-! # Actual coefficient-matrix permutations and sparse row output

Both old and new monomial catalogues are explicit encoded input lists. A
first-match word lookup supplies the column permutation. Missing columns use
zero; on proved coordinate equivalences the permutation is exact.
-/

namespace ImpDichotomy.Complexity.MonomialMatrixMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open OrderedPolynomialCoordinates

abbrev Word := List ℕ
abbrev Catalogue := List Word
abbrev RowData := List RationalCoefficient
abbrev MatrixData := List RowData
abbrev wordEncoding := MonomialCodeMachine.wordEncoding
abbrev catalogueEncoding := MonomialCodeMachine.outputEncoding

def column (pair : Word × (Catalogue × RowData)) : RationalCoefficient :=
  let found := ListIndexOfMachine.indexOf (pair.2.1,pair.1)
  if found.1 then IndexedPolynomialMachine.lookupValue (found.2,pair.2.2) else .rawZero

noncomputable def columnComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding wordEncoding
      (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding)) RawFractionMachine.encoding column := by
  let ec := ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding
  let ein := ProductMachine.encoding wordEncoding ec
  have hw := productFirstTotalComputableInPolyTime wordEncoding ec
  have hc := productSecondTotalComputableInPolyTime wordEncoding ec
  have ho := MachineComposition.comp hc (productFirstTotalComputableInPolyTime catalogueEncoding RationalRowMachine.encoding)
  have hr := MachineComposition.comp hc (productSecondTotalComputableInPolyTime catalogueEncoding RationalRowMachine.encoding)
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hw)
    (ListIndexOfMachine.computableInPolyTime wordEncoding NatListEqualityMachine.computableInPolyTime)
  have hb := MachineComposition.comp hf (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hi := MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hr)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  simpa only [Function.comp_def,column,ein,ec] using ConditionalMachine.branchComputableInPolyTime
    ein RawFractionMachine.encoding .separator hb hv
    (constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawZero)

def reorder (pair : Catalogue × (Catalogue × RowData)) : RowData :=
  pair.1.map (fun w => column (w,pair.2))

noncomputable def reorderComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding catalogueEncoding
      (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding)) RationalRowMachine.encoding reorder :=
  encodedListMapWithContextComputableInPolyTime wordEncoding RawFractionMachine.encoding
    (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding) column columnComputableInPolyTime

def matrixEntry (pair : RowData × (Catalogue × Catalogue)) : RowData :=
  reorder (pair.2.1,(pair.2.2,pair.1))

noncomputable def matrixEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RationalRowMachine.encoding
      (ProductMachine.encoding catalogueEncoding catalogueEncoding)) RationalRowMachine.encoding matrixEntry := by
  let ec := ProductMachine.encoding catalogueEncoding catalogueEncoding
  have hr := productFirstTotalComputableInPolyTime RationalRowMachine.encoding ec
  have hc := productSecondTotalComputableInPolyTime RationalRowMachine.encoding ec
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime catalogueEncoding catalogueEncoding)
  have ho := MachineComposition.comp hc (productSecondTotalComputableInPolyTime catalogueEncoding catalogueEncoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hr)) reorderComputableInPolyTime

def matrix (pair : Catalogue × (Catalogue × MatrixData)) : MatrixData :=
  pair.2.2.map (fun r => reorder (pair.1,(pair.2.1,r)))

noncomputable def matrixComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding catalogueEncoding
      (ProductMachine.encoding catalogueEncoding RowReductionMachine.encoding)) RowReductionMachine.encoding matrix := by
  let ec := ProductMachine.encoding catalogueEncoding RowReductionMachine.encoding
  have hn := productFirstTotalComputableInPolyTime catalogueEncoding ec
  have hc := productSecondTotalComputableInPolyTime catalogueEncoding ec
  have ho := MachineComposition.comp hc (productFirstTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)
  have hm := MachineComposition.comp hc (productSecondTotalComputableInPolyTime catalogueEncoding RowReductionMachine.encoding)
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hm
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn ho)
  exact MachineComposition.comp hs (encodedListMapWithContextComputableInPolyTime RationalRowMachine.encoding
    RationalRowMachine.encoding (ProductMachine.encoding catalogueEncoding catalogueEncoding) matrixEntry matrixEntryComputableInPolyTime)

def polynomial (pair : Catalogue × RowData) : List SparseQueryMachine.TermData :=
  IndexedContextMapMachine.mapFrom CoefficientPolynomialMachine.entry pair.2 0 pair.1

noncomputable def polynomialComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding)
      SparseQueryMachine.termsEncoding polynomial :=
  IndexedContextMapMachine.computableInPolyTime wordEncoding IndexedPolynomialMachine.termEncoding
    RationalRowMachine.encoding CoefficientPolynomialMachine.entry CoefficientPolynomialMachine.entryComputableInPolyTime

def catalogue {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) : Catalogue := List.ofFn (fun i => monomialData (e i))

theorem catalogue_nodup {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) : (catalogue e).Nodup :=
  List.nodup_ofFn_ofInjective (monomialData_injective.comp e.injective)

theorem catalogue_index {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (a : BoundedMonomial (Fin n) d) :
    ListIndexOfMachine.indexOf (catalogue e,monomialData a)=(true,(e.symm a).val) := by
  let j : Fin (catalogue e).length := ⟨(e.symm a).val,by simpa only [catalogue,List.length_ofFn] using (e.symm a).isLt⟩
  have hj : (catalogue e).get j = monomialData a := by simp [catalogue,j]
  have h := ListIndexOfMachine.indexOf_get (catalogue e) (catalogue_nodup e) j
  rw [hj] at h
  exact h

theorem column_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (r : Row M) (a : BoundedMonomial (Fin n) d) :
    column (monomialData a,(catalogue e,RationalRowMachine.canonicalRow r))=RationalCoefficient.ofRat (r (e.symm a)) := by
  rw [column,catalogue_index]
  exact RationalRowMachine.lookup_canonicalRow r (e.symm a)

def coordinateReindex {n d M N : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (e' : Fin N ≃ BoundedMonomial (Fin n) d) : Row M ≃ₗ[ℚ] Row N :=
  LinearEquiv.funCongrLeft ℚ ℚ (e'.trans e.symm)

theorem reorder_canonical {n d M N : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (e' : Fin N ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    reorder (catalogue e',(catalogue e,RationalRowMachine.canonicalRow r))=
      RationalRowMachine.canonicalRow (coordinateReindex e e' r) := by
  rw [reorder,catalogue,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact column_canonical e r (e' i)

theorem polynomial_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    polynomial (catalogue e,RationalRowMachine.canonicalRow r)=
      List.ofFn (fun i => (RationalCoefficient.ofRat (r i),monomialData (e i))) := by
  rw [polynomial,catalogue,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [CoefficientPolynomialMachine.entry,Nat.zero_add,RationalRowMachine.lookup_canonicalRow]

theorem polynomialMap_coordinateReindex {n d M N : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (e' : Fin N ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    polynomialMap e' (coordinateReindex e e' r)=polynomialMap e r := by
  apply MvPolynomial.ext
  intro α
  by_cases hα:α.degree≤d
  · let a : BoundedMonomial (Fin n) d := ⟨α,hα⟩
    have hc (k : ℕ) (f : Fin k ≃ BoundedMonomial (Fin n) d) (v : Row k) :
        (polynomialMap f v).coeff α=v (f.symm a) := by
      simpa only [Equiv.apply_symm_apply] using coeff_polynomialMap f v (f.symm a)
    rw [hc,hc]
    change r (e.symm (e' (e'.symm a)))=r (e.symm a)
    rw [Equiv.apply_symm_apply]
  · have hz (k : ℕ) (f : Fin k ≃ BoundedMonomial (Fin n) d) (v : Row k) :
        (polynomialMap f v).coeff α=0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hα ((MvPolynomial.le_totalDegree hmem).trans (degree_polynomialMap f v))
    rw [hz,hz]

end ImpDichotomy.Complexity.MonomialMatrixMachine

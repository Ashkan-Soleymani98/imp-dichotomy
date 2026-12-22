import ImpDichotomy.Complexity.MachineMonomialMatrix
import ImpDichotomy.Complexity.MachineRawFractionZero

/-! # Actual extraction of sparse polynomial coefficient vectors

Terms with the same exponent are added exactly, including cancellation.
Repeated factors are compared as multisets, never as sets. This normalizes
arbitrary sparse presentations before the Gröbner converse tests degrees.
-/

namespace ImpDichotomy.Complexity.SparseCoefficientMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine OrderedPolynomialCoordinates

abbrev PolynomialData := List SparseQueryMachine.TermData
abbrev polynomialEncoding := SparseQueryMachine.termsEncoding
abbrev polynomialsEncoding := FoldMachine.listEncoding polynomialEncoding

def contribution (pair : SparseQueryMachine.TermData × Word) : RationalCoefficient :=
  if MonomialOrderMachine.equalExponents (pair.1.2,pair.2) then pair.1.1 else .rawZero

noncomputable def contributionComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding IndexedPolynomialMachine.termEncoding wordEncoding)
      RawFractionMachine.encoding contribution := by
  let ein := ProductMachine.encoding IndexedPolynomialMachine.termEncoding wordEncoding
  have ht := productFirstTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
  have hw := productSecondTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding wordEncoding)
  have hf := MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding wordEncoding)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hw)
    MonomialOrderMachine.equalExponentsComputableInPolyTime
  exact ConditionalMachine.branchComputableInPolyTime ein RawFractionMachine.encoding .separator heq hc
    (constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawZero)

def entry (pair : PolynomialData × Word) : RationalCoefficient :=
  NormalizedFractionMachine.normalize (AssignedPolynomialMachine.sumValues (pair.1.map (fun t => contribution (t,pair.2))))

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialEncoding wordEncoding) RawFractionMachine.encoding entry := by
  have hm := encodedListMapWithContextComputableInPolyTime IndexedPolynomialMachine.termEncoding RawFractionMachine.encoding
    wordEncoding contribution contributionComputableInPolyTime
  exact MachineComposition.comp (MachineComposition.comp hm AssignedPolynomialMachine.sumComputableInPolyTime)
    NormalizedFractionMachine.computableInPolyTime

def row (pair : Catalogue × PolynomialData) : RowData := pair.1.map (fun w => entry (pair.2,w))

noncomputable def rowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding catalogueEncoding polynomialEncoding) RationalRowMachine.encoding row := by
  have he := MachineComposition.comp (productSwapComputableInPolyTime wordEncoding polynomialEncoding) entryComputableInPolyTime
  exact encodedListMapWithContextComputableInPolyTime wordEncoding RawFractionMachine.encoding polynomialEncoding
    (fun pair : Word × PolynomialData => entry (pair.2,pair.1)) he

def matrix (pair : List PolynomialData × Catalogue) : MatrixData := pair.1.map (fun f => row (pair.2,f))

noncomputable def matrixComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialsEncoding catalogueEncoding) RowReductionMachine.encoding matrix := by
  have he := MachineComposition.comp (productSwapComputableInPolyTime polynomialEncoding catalogueEncoding) rowComputableInPolyTime
  exact encodedListMapWithContextComputableInPolyTime polynomialEncoding RationalRowMachine.encoding catalogueEncoding
    (fun pair : PolynomialData × Catalogue => row (pair.2,pair.1)) he

theorem factors_equalExponents {n d k : ℕ} (t : Term (Fin n) k) (a : BoundedMonomial (Fin n) d) :
    MonomialOrderMachine.equalExponents (t.factors.map Fin.val,monomialData a)=true ↔
      (t.factors : Multiset (Fin n)).toFinsupp=a.val := by
  rw [MonomialOrderMachine.equalExponents_eq_true]
  constructor
  · intro h
    ext i
    have hh := h i.val
    simpa only [List.count_map_of_injective _ _ Fin.val_injective i,monomialData_count,
      Multiset.toFinsupp_apply,Multiset.coe_count] using hh
  · intro h j
    by_cases hj:j<n
    · have hh:=congrArg (fun f : Fin n →₀ ℕ => f ⟨j,hj⟩) h
      rw [List.count_map_of_injective _ _ Fin.val_injective ⟨j,hj⟩,monomialData_count a ⟨j,hj⟩]
      simpa only [Multiset.toFinsupp_apply,Multiset.coe_count] using hh
    · have hz : (t.factors.map Fin.val).count j=0 := by
        apply List.count_eq_zero.mpr
        intro hm
        obtain ⟨i,_,hij⟩ := List.mem_map.mp hm
        exact hj (hij ▸ i.isLt)
      rw [hz,monomialData_count_outside a (Nat.le_of_not_gt hj)]

theorem contribution_value {n d k : ℕ} (t : Term (Fin n) k) (a : BoundedMonomial (Fin n) d) :
    (contribution (IndexedPolynomialMachine.prepareTerm t,monomialData a)).value=t.toMvPolynomial.coeff a.val := by
  have ht : t.toMvPolynomial=MvPolynomial.monomial (t.factors : Multiset (Fin n)).toFinsupp t.coefficient.value := by
    rw [Term.toMvPolynomial,monomialPolynomial_eq_monomial,MvPolynomial.C_mul_monomial,mul_one]
  rw [ht,MvPolynomial.coeff_monomial]
  by_cases h:(t.factors : Multiset (Fin n)).toFinsupp=a.val
  · have he := (factors_equalExponents t a).mpr h
    simp only [contribution,IndexedPolynomialMachine.prepareTerm,he,if_true,h]
  · have he : MonomialOrderMachine.equalExponents (t.factors.map Fin.val,monomialData a)=false :=
      Bool.eq_false_iff.mpr (fun hh => h ((factors_equalExponents t a).mp hh))
    simp [contribution,IndexedPolynomialMachine.prepareTerm,he,h,RationalCoefficient.rawZero,RationalCoefficient.value]

theorem entry_erased {n d k : ℕ} (f : SparsePolynomial (Fin n) k) (a : BoundedMonomial (Fin n) d) :
    entry (f.terms.map IndexedPolynomialMachine.prepareTerm,monomialData a)=RationalCoefficient.ofRat (f.toMvPolynomial.coeff a.val) := by
  have hs (ts : List (Term (Fin n) k)) :
      ((ts.map IndexedPolynomialMachine.prepareTerm).map (fun t => (contribution (t,monomialData a)).value)).sum=
        (ts.map Term.toMvPolynomial).sum.coeff a.val := by
    induction ts with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons,List.sum_cons,MvPolynomial.coeff_add,contribution_value,ih]
  rw [entry,NormalizedFractionMachine.normalize,MatrixVectorMachine.value_sumValues]
  simp only [List.map_map,Function.comp_def]
  simpa only [List.map_map,Function.comp_def,SparsePolynomial.toMvPolynomial] using
    congrArg RationalCoefficient.ofRat (hs f.terms)

def coefficientVector {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (f : MvPolynomial (Fin n) ℚ) : Row M :=
  fun i => f.coeff (e i).val

theorem row_erased {n d k M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (f : SparsePolynomial (Fin n) k) :
    row (catalogue e,f.terms.map IndexedPolynomialMachine.prepareTerm)=RationalRowMachine.canonicalRow (coefficientVector e f.toMvPolynomial) := by
  rw [row,catalogue,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact entry_erased f (e i)

theorem polynomialMap_coefficientVector {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (f : MvPolynomial (Fin n) ℚ) (hf : f.totalDegree≤d) : polynomialMap e (coefficientVector e f)=f := by
  obtain ⟨r,rfl⟩ := polynomialMap_surjective_bounded e f hf
  have heq : coefficientVector e (polynomialMap e r)=r := by
    funext i
    exact coeff_polynomialMap e r i
  rw [heq]

end ImpDichotomy.Complexity.SparseCoefficientMachine

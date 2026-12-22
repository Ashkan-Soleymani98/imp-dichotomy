import ImpDichotomy.Complexity.PolynomialMultiplesCorrectness
import ImpDichotomy.Complexity.MachineRowSpan

/-! # Actual ideal membership from a supplied truncated Gröbner output

The machine normalizes sparse coefficients, builds all degree-admissible
monomial multiples and uses checked rational rank comparison. The correctness
premise describes the supplied polynomials mathematically; the runtime is
unconditional on every encoded input, including cancelling presentations.
-/

namespace ImpDichotomy.Complexity.GroebnerMembershipMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine OrderedPolynomialCoordinates

def encoding : FinEncoding (PolynomialData × (List PolynomialData × Catalogue)) :=
  ProductMachine.encoding polynomialEncoding (ProductMachine.encoding polynomialsEncoding catalogueEncoding)

def check (d : ℕ) (pair : PolynomialData × (List PolynomialData × Catalogue)) : Bool :=
  RowSpanMachine.check (SparseCoefficientMachine.matrix (PolynomialMultiplesMachine.multiples d pair.2,pair.2.2),
    SparseCoefficientMachine.row (pair.2.2,pair.1))

noncomputable def computableInPolyTime (d : ℕ) : TM2ComputableInPolyTime encoding finEncodingBoolBool (check d) := by
  let ec := ProductMachine.encoding polynomialsEncoding catalogueEncoding
  have hq := productFirstTotalComputableInPolyTime polynomialEncoding ec
  have hc := productSecondTotalComputableInPolyTime polynomialEncoding ec
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime polynomialsEncoding catalogueEncoding)
  have hm := MachineComposition.comp hc (PolynomialMultiplesMachine.computableInPolyTime d)
  have hrows := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hw)
    SparseCoefficientMachine.matrixComputableInPolyTime
  have hrow := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hq) SparseCoefficientMachine.rowComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hrow) RowSpanMachine.computableInPolyTime

theorem coefficient_rows_map {n d k M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (ps : List (SparsePolynomial (Fin n) k)) (hdeg : ∀ p ∈ ps, p.toMvPolynomial.totalDegree≤d) :
    (rowSpan (ps.map (fun p => coefficientVector e p.toMvPolynomial))).map (polynomialMap e)=
      Submodule.span ℚ {f | f ∈ ps.map SparsePolynomial.toMvPolynomial} := by
  rw [rowSpan,Submodule.map_span]
  apply congrArg (Submodule.span ℚ)
  ext f
  simp only [Set.mem_image,Set.mem_setOf_eq]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨p,hp,(polynomialMap_coefficientVector e p.toMvPolynomial (hdeg p hp)).symm⟩
  · intro hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact ⟨coefficientVector e p.toMvPolynomial,List.mem_map.mpr ⟨p,hp,rfl⟩,
      polynomialMap_coefficientVector e p.toMvPolynomial (hdeg p hp)⟩

theorem coefficient_mem_rows_iff {n d k M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (ps : List (SparsePolynomial (Fin n) k)) (hdeg : ∀ p ∈ ps, p.toMvPolynomial.totalDegree≤d)
    (f : MvPolynomial (Fin n) ℚ) (hfd : f.totalDegree≤d) :
    coefficientVector e f ∈ rowSpan (ps.map (fun p => coefficientVector e p.toMvPolynomial)) ↔
      f ∈ Submodule.span ℚ {g | g ∈ ps.map SparsePolynomial.toMvPolynomial} := by
  rw [← coefficient_rows_map e ps hdeg]
  have hf := polynomialMap_coefficientVector e f hfd
  constructor
  · intro h
    exact ⟨coefficientVector e f,h,hf⟩
  · rintro ⟨v,hv,hvf⟩
    have heq : v=coefficientVector e f := (polynomialMap_injective e) (hvf.trans hf.symm)
    rwa [← heq]

theorem check_correct {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (fs : List (SparsePolynomial (Fin n) d))
    (hfs : ∀ f : MvPolynomial (Fin n) ℚ, f ∈ fs.map SparsePolynomial.toMvPolynomial ↔
      f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex I ∧ f.totalDegree≤d)
    (q : SparsePolynomial (Fin n) d) :
    check d (q.terms.map IndexedPolynomialMachine.prepareTerm,
      (fs.map (fun f => f.terms.map IndexedPolynomialMachine.prepareTerm),catalogue e))=true ↔ q.toMvPolynomial ∈ I := by
  let ps := PolynomialMultiplesMachine.typedMultiples e fs
  have hspan := PolynomialMultiplesMachine.typedMultiples_span e I fs hfs
  have hdeg (p : SparsePolynomial (Fin n) (d+d)) (hp : p ∈ ps) : p.toMvPolynomial.totalDegree≤d := by
    have hm : p.toMvPolynomial ∈ Submodule.span ℚ {f | f ∈ ps.map SparsePolynomial.toMvPolynomial} :=
      Submodule.subset_span (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [hspan] at hm
    exact hm.2
  have hm : SparseCoefficientMachine.matrix
      (ps.map (fun f => f.terms.map IndexedPolynomialMachine.prepareTerm),catalogue e)=
        (ps.map (fun p => coefficientVector e p.toMvPolynomial)).map RationalRowMachine.canonicalRow := by
    simp only [SparseCoefficientMachine.matrix,List.map_map,Function.comp_def,row_erased]
  rw [check,← PolynomialMultiplesMachine.typedMultiples_erased e fs]
  change RowSpanMachine.check
    (SparseCoefficientMachine.matrix (ps.map (fun f => f.terms.map IndexedPolynomialMachine.prepareTerm),catalogue e),
      SparseCoefficientMachine.row (catalogue e,q.terms.map IndexedPolynomialMachine.prepareTerm))=true ↔ _
  rw [hm,row_erased,RowSpanMachine.check_canonical_eq_true_iff,
    coefficient_mem_rows_iff e ps hdeg q.toMvPolynomial (SparsePolynomial.totalDegree_toMvPolynomial_le q),hspan]
  exact ⟨fun h => h.1,fun h => ⟨h,SparsePolynomial.totalDegree_toMvPolynomial_le q⟩⟩

end ImpDichotomy.Complexity.GroebnerMembershipMachine

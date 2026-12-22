import ImpDichotomy.Complexity.BinaryMonomialCatalogueCorrectness
import ImpDichotomy.Complexity.MachineMeasuredComposition
import ImpDichotomy.Complexity.MachineTruncatedGroebner
import ImpDichotomy.Complexity.MachineSparseCoefficients
import ImpDichotomy.Complexity.MachineTaylorIdealPolynomials

/-! # Uniform output-sensitive truncated Gröbner conversion

The input is binary n,d and a binary sparse rational basis presentation.
The actual catalogue, coefficient assembly, reduced elimination, divisor
filter and writer are composed as finite TM2 programs. The execution bound
is polynomial in choose(n+d,d) plus the complete source encoding length.
-/

namespace ImpDichotomy.Complexity.UniformGroebnerMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine

def encoding := ProductMachine.encoding BinaryMonomialCatalogueMachine.encoding polynomialsEncoding
def argumentEncoding := ProductMachine.encoding catalogueEncoding polynomialsEncoding

def backend (pair : Catalogue × List PolynomialData) : List PolynomialData :=
  TruncatedGroebnerMachine.convert (pair.1,SparseCoefficientMachine.matrix (pair.2,pair.1))

noncomputable def backendComputableInPolyTime :
    TM2ComputableInPolyTime argumentEncoding polynomialsEncoding backend := by
  have hw := productFirstTotalComputableInPolyTime catalogueEncoding polynomialsEncoding
  have hg := productSecondTotalComputableInPolyTime catalogueEncoding polynomialsEncoding
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hw)
    SparseCoefficientMachine.matrixComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hm)
    TruncatedGroebnerMachine.computableInPolyTime

def argument (input : (ℕ × ℕ) × List PolynomialData) : Catalogue × List PolynomialData :=
  (BinaryMonomialCatalogueMachine.codes input.1,input.2)

def convert (input : (ℕ × ℕ) × List PolynomialData) : List PolynomialData := backend (argument input)

def measure (input : (ℕ × ℕ) × List PolynomialData) : ℕ :=
  (input.1.1+input.1.2).choose input.1.2+(encoding.encode input).length+1

noncomputable def computer : Σp : Polynomial ℕ,
    TM2ComputableWithin encoding polynomialsEncoding convert (fun input => p.eval (measure input)) := by
  have hin (input : (ℕ × ℕ) × List PolynomialData) : (encoding.encode input).length ≤ measure input := by
    unfold measure
    omega
  have hp := productFirstTotalComputableInPolyTime BinaryMonomialCatalogueMachine.encoding polynomialsEncoding
  have hmeasure (input : (ℕ × ℕ) × List PolynomialData) :
      BinaryMonomialCatalogueMachine.measure input.1 ≤ measure input := by
    simp only [BinaryMonomialCatalogueMachine.measure,measure,encoding,ProductMachine.encoding_length]
    omega
  have hc := TM2ComputableWithin.prePolynomial hp BinaryMonomialCatalogueMachine.outputSensitiveComputable measure hin hmeasure
  have hb := TM2ComputableWithin.ofPolynomialMeasured
    (productSecondTotalComputableInPolyTime BinaryMonomialCatalogueMachine.encoding polynomialsEncoding) measure hin
  have ha := TM2ComputableWithin.fanoutMeasured ProductMachine.Symbol.separator hc hb hin
  have h := TM2ComputableWithin.postPolynomial ha hin backendComputableInPolyTime
  exact ⟨_,h⟩

noncomputable def timePolynomial := computer.1
noncomputable def computableWithin :
    TM2ComputableWithin encoding polynomialsEncoding convert (fun input => timePolynomial.eval (measure input)) := computer.2

theorem matrix_erased {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (gs : List (SparsePolynomial (Fin n) d)) :
    SparseCoefficientMachine.matrix (gs.map TaylorIdealPolynomialMachine.erasePolynomial,catalogue e)=
      (gs.map (fun g => coefficientVector e g.toMvPolynomial)).map RationalRowMachine.canonicalRow := by
  simp only [SparseCoefficientMachine.matrix,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro g _
  exact SparseCoefficientMachine.row_erased e g

theorem coefficient_rows_span {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (gs : List (SparsePolynomial (Fin n) d)) :
    (rowSpan (gs.map (fun g => coefficientVector e g.toMvPolynomial))).map
      (OrderedPolynomialCoordinates.polynomialMap e)=
      Submodule.span ℚ {f | f∈gs.map SparsePolynomial.toMvPolynomial} := by
  rw [rowSpan,Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hv
    rw [SparseCoefficientMachine.polynomialMap_coefficientVector e g.toMvPolynomial g.totalDegree_toMvPolynomial_le]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  · intro hf
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hf
    refine ⟨coefficientVector e g.toMvPolynomial,List.mem_map.mpr ⟨g,hg,rfl⟩,?_⟩
    exact SparseCoefficientMachine.polynomialMap_coefficientVector e g.toMvPolynomial g.totalDegree_toMvPolynomial_le

theorem conversion_spec {n d : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (gs : List (SparsePolynomial (Fin n) d))
    (hspan : Submodule.span ℚ {f | f∈gs.map SparsePolynomial.toMvPolynomial}=Groebner.truncatedIdealSpace I d) :
    ∃ output : List (SparsePolynomial (Fin n) d),
      convert ((n,d),gs.map TaylorIdealPolynomialMachine.erasePolynomial)=output.map TaylorIdealPolynomialMachine.erasePolynomial ∧
      output.length≤(n+d).choose d ∧
      ∀ f : MvPolynomial (Fin n) ℚ,f∈output.map SparsePolynomial.toMvPolynomial ↔
        f∈Groebner.reducedGroebnerSet MonomialOrder.degLex I ∧ f.totalDegree≤d := by
  let e:=orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d
  let rows:=gs.map (fun g => coefficientVector e g.toMvPolynomial)
  have hs : (rowSpan rows).map (OrderedPolynomialCoordinates.polynomialMap e)=Groebner.truncatedIdealSpace I d :=
    (coefficient_rows_span e gs).trans hspan
  obtain ⟨bs,hconvert,hlen,hbs⟩ := TruncatedGroebnerMachine.conversion_spec MonomialOrder.degLex
    (fun _ => MvPolynomial.degree_degLexDegree) e (orderedMonomialEquiv_strictAnti MonomialOrder.degLex d) I rows hs
  refine ⟨bs.map (fun b => orderedCoefficientQuery e b.row),?_,?_,?_⟩
  · rw [convert,argument,backend,BinaryMonomialCatalogueMachine.codes_ofFn]
    change TruncatedGroebnerMachine.convert (catalogue e,
      SparseCoefficientMachine.matrix (gs.map TaylorIdealPolynomialMachine.erasePolynomial,catalogue e))=_
    rw [matrix_erased,hconvert]
    rw [List.map_map]
    rfl
  · simpa only [List.length_map,orderedMonomials_length] using hlen
  · simpa only [List.map_map,Function.comp_def] using hbs

end ImpDichotomy.Complexity.UniformGroebnerMachine

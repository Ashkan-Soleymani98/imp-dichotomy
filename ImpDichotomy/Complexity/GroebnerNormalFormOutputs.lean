import ImpDichotomy.Complexity.PolynomialNormalFormOutputs
import ImpDichotomy.Complexity.MachineGroebnerNormalForm
import ImpDichotomy.Complexity.PolynomialMultiplesCorrectness

/-! # Actual normal forms from a computed Gröbner truncation

The degree-admissible monomial multiples of the supplied truncation span
the entire truncated ideal space. Actual binary matrix preparation and the
normal-form backend therefore compute the canonical remainder using just
that truncation. No ideal membership or division oracle is supplied.
-/

namespace ImpDichotomy.Complexity.GroebnerNormalFormMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine OrderedPolynomialCoordinates

def normalForm (d : ℕ) (input : Input) : PolynomialData :=
  FixedDegreeNormalFormMachine.convert d (prepare d input)

noncomputable def normalFormComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding polynomialEncoding (normalForm d) :=
  MachineComposition.comp (computableInPolyTime d) (FixedDegreeNormalFormMachine.computableInPolyTime d)

theorem normalForm_spec {n d : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (gs : List (SparsePolynomial (Fin n) d))
    (hgs : ∀ f : MvPolynomial (Fin n) ℚ,
      f ∈ gs.map SparsePolynomial.toMvPolynomial ↔
        f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex I ∧ f.totalDegree ≤ d)
    (query : SparsePolynomial (Fin n) d) :
    ∃ r : SparsePolynomial (Fin n) d,
      normalForm d (List.replicate n (),
        (TaylorIdealPolynomialMachine.erasePolynomial query,
          (gs.map TaylorIdealPolynomialMachine.erasePolynomial,catalogue (finiteMonomialIndex n d).symm))) =
        TaylorIdealPolynomialMachine.erasePolynomial r ∧
      Groebner.IsStandardNormalForm MonomialOrder.degLex I query.toMvPolynomial r.toMvPolynomial ∧
      ∀ s : MvPolynomial (Fin n) ℚ,
        query.toMvPolynomial - s ∈ I → Groebner.StandardPolynomial MonomialOrder.degLex I s →
        s = r.toMvPolynomial := by
  let e := (finiteMonomialIndex n d).symm
  let ps := PolynomialMultiplesMachine.typedMultiples e gs
  have hspace := PolynomialMultiplesMachine.typedMultiples_span e I gs hgs
  have hdeg (p : SparsePolynomial (Fin n) (d+d)) (hp : p ∈ ps) : p.toMvPolynomial.totalDegree ≤ d := by
    have hm : p.toMvPolynomial ∈ Submodule.span ℚ {f | f ∈ ps.map SparsePolynomial.toMvPolynomial} :=
      Submodule.subset_span (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [hspace] at hm
    exact hm.2
  let rows := ps.map (fun p => coefficientVector e p.toMvPolynomial)
  have hspan : (rowSpan rows).map (coefficientPolynomialMap n d) = Groebner.truncatedIdealSpace I d := by
    have h := GroebnerMembershipMachine.coefficient_rows_map e ps hdeg
    rw [FixedDegreeGroebnerMachine.polynomialMap_finiteMonomialIndex] at h
    exact h.trans hspace
  obtain ⟨r,hout,hnormal,hunique⟩ := FixedDegreeNormalFormMachine.conversion_spec I rows hspan query
  refine ⟨r,?_,hnormal,hunique⟩
  have hm : SparseCoefficientMachine.matrix
      (ps.map TaylorIdealPolynomialMachine.erasePolynomial,catalogue e) =
        rows.map RationalRowMachine.canonicalRow := by
    simp only [SparseCoefficientMachine.matrix,rows,List.map_map,Function.comp_def,
      TaylorIdealPolynomialMachine.erasePolynomial,row_erased]
  have hmult : PolynomialMultiplesMachine.multiples d
      (gs.map TaylorIdealPolynomialMachine.erasePolynomial,catalogue e) =
        ps.map TaylorIdealPolynomialMachine.erasePolynomial :=
    (PolynomialMultiplesMachine.typedMultiples_erased e gs).symm
  simp only [normalForm,prepare]
  change FixedDegreeNormalFormMachine.convert d
    ((List.replicate n (),SparseCoefficientMachine.matrix
      (PolynomialMultiplesMachine.multiples d
        (gs.map TaylorIdealPolynomialMachine.erasePolynomial,catalogue e),catalogue e)),
      TaylorIdealPolynomialMachine.erasePolynomial query) = _
  rw [hmult,hm]
  exact hout

end ImpDichotomy.Complexity.GroebnerNormalFormMachine

namespace ImpDichotomy.Complexity.GroebnerNormalFormOutputs

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine PolynomialNormalFormOutputs

variable {D : Type} [Fintype D] {d : ℕ}

def argument (d : ℕ) (basis : Bits → List PolynomialData) (bits : Bits) : GroebnerNormalFormMachine.Input :=
  (PointBasisOutputMachine.declarations bits,GroebnerMembershipComplexity.argument d basis bits)

noncomputable def argumentComputableInPolyTime (d : ℕ) (basis : Bits → List PolynomialData)
    (htime : TM2ComputableInPolyTime bitsEncoding polynomialsEncoding basis) :
    TM2ComputableInPolyTime bitsEncoding GroebnerNormalFormMachine.encoding (argument d basis) :=
  fanoutComputableInPolyTime false PointBasisOutputMachine.declarationsComputableInPolyTime
    (GroebnerMembershipComplexity.argumentComputableInPolyTime d basis htime)

def program (Γ : Language D) (d : ℕ) (basis : Bits → List PolynomialData) (bits : Bits) : PolynomialData :=
  if InputValidationMachine.bitsCheck Γ d bits then
    GroebnerNormalFormMachine.normalForm d (argument d basis bits) else []

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) (basis : Bits → List PolynomialData)
    (htime : TM2ComputableInPolyTime bitsEncoding polynomialsEncoding basis) :
    TM2ComputableInPolyTime bitsEncoding polynomialEncoding (program Γ d basis) := by
  have hy := MachineComposition.comp (argumentComputableInPolyTime d basis htime)
    (GroebnerNormalFormMachine.normalFormComputableInPolyTime d)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding polynomialEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hy
    (constantEncodedComputableInPolyTime bitsEncoding polynomialEncoding [])

theorem program_spec (Γ : Language D) (label : D → ℚ) (basis : Bits → List PolynomialData)
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d basis) :
    NormalFormSpec Γ label d (program Γ d basis) := by
  intro q
  obtain ⟨gs,hbasis,_,hgs⟩ := hspec q
  obtain ⟨r,hout,hnormal,hunique⟩ := GroebnerNormalFormMachine.normalForm_spec
    (q.instance.vanishingIdeal label) gs hgs q.polynomial
  refine ⟨r,?_,hnormal.1,hnormal.2,hunique⟩
  rw [program,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true,argument,GroebnerMembershipComplexity.argument]
  rw [PointBasisOutputMachine.declarations_encode,GroebnerMembershipComplexity.queryTerms_encode,
    hbasis,CoefficientPolynomialMachine.codes_ofFn]
  exact hout

theorem exists_basis_and_normalForm (Γ : Language D) (label : D → ℚ) (hspan : SpanCondition Γ d label) :
    ∃ (basis : Bits → List PolynomialData) (normalForm : Bits → PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding polynomialEncoding normalForm ∧
      SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d basis ∧
      NormalFormSpec Γ label d normalForm := by
  obtain ⟨basis,⟨htime⟩,hspec⟩ := SpanConditionGroebnerOutputs.exists_program_of_taylorCSP_inP
    Γ label hspan TaylorCSPTractability.taylorCSPTractable
  exact ⟨basis,program Γ d basis,⟨htime⟩,⟨computableInPolyTime Γ d basis htime⟩,hspec,program_spec Γ label basis hspec⟩

theorem exists_generated_basis_and_normalForm [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label) :
    ∃ (basis : Bits → List PolynomialData) (normalForm : Bits → PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding polynomialEncoding normalForm ∧
      SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d basis ∧
      GeneratedNormalFormSpec Γ label d normalForm := by
  obtain ⟨basis,normalForm,hbasis,hnormal,hspec,hnormalspec⟩ := exists_basis_and_normalForm Γ label hspan
  exact ⟨basis,normalForm,hbasis,hnormal,hspec.generated hlabel,hnormalspec.generated hlabel⟩

end ImpDichotomy.Complexity.GroebnerNormalFormOutputs

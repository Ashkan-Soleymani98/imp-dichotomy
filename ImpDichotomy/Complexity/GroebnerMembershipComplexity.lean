import ImpDichotomy.Complexity.MachineGroebnerMembership
import ImpDichotomy.Complexity.SpanConditionGroebnerOutputs
import ImpDichotomy.Complexity.NegativeDichotomy
import ImpDichotomy.Complexity.PolynomialClassEquality

/-! # A genuine truncated Gröbner program decides the original binary IMP language

All-bit validation, parsing, coefficient normalization, bounded multiplication
and rank comparison are actual finite machines. In the hard branch, such a
program implies literal equality of the existing InP and InNP language classes.
-/

namespace ImpDichotomy.Complexity.GroebnerMembershipComplexity

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine

variable {D : Type} [Fintype D] {d : ℕ}

def queryTerms (bits : Bits) : PolynomialData :=
  ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))).2.2

noncomputable def queryTermsComputableInPolyTime : TM2ComputableInPolyTime bitsEncoding polynomialEncoding queryTerms := by
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hp := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  exact MachineComposition.comp (MachineComposition.comp hp
    (productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et)))
    (productSecondTotalComputableInPolyTime ec et)

def argument (d : ℕ) (prog : Bits → List PolynomialData) (bits : Bits) : PolynomialData × (List PolynomialData × Catalogue) :=
  (queryTerms bits,(prog bits,MonomialCodeMachine.codes d (PointBasisOutputMachine.declarations bits)))

noncomputable def argumentComputableInPolyTime (d : ℕ) (prog : Bits → List PolynomialData)
    (htime : TM2ComputableInPolyTime bitsEncoding polynomialsEncoding prog) :
    TM2ComputableInPolyTime bitsEncoding GroebnerMembershipMachine.encoding (argument d prog) := by
  have hm := MachineComposition.comp PointBasisOutputMachine.declarationsComputableInPolyTime (MonomialCodeMachine.computableInPolyTime d)
  exact fanoutComputableInPolyTime false queryTermsComputableInPolyTime (fanoutComputableInPolyTime false htime hm)

def check (Γ : Language D) (d : ℕ) (prog : Bits → List PolynomialData) (bits : Bits) : Bool :=
  if InputValidationMachine.bitsCheck Γ d bits then GroebnerMembershipMachine.check d (argument d prog bits) else true

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) (prog : Bits → List PolynomialData)
    (htime : TM2ComputableInPolyTime bitsEncoding polynomialsEncoding prog) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (check Γ d prog) := by
  have hy := MachineComposition.comp (argumentComputableInPolyTime d prog htime) (GroebnerMembershipMachine.computableInPolyTime d)
  have h := ConditionalMachine.branchComputableInPolyTime bitsEncoding finEncodingBoolBool false
    (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hy
    (constantBooleanComputableInPolyTime true)
  simpa only [check,Function.comp_def] using h

omit [Fintype D] in
theorem queryTerms_encode {Γ : Language D} (q : Input Γ d) :
    queryTerms ((BinaryInput.inputCodec Γ d).encode q)=q.polynomial.terms.map IndexedPolynomialMachine.prepareTerm := by
  simp only [queryTerms,BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  rfl

omit [Fintype D] in
theorem check_encode_correct (Γ : Language D) (label : D → ℚ) (prog : Bits → List PolynomialData)
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog) (q : Input Γ d) :
    check Γ d prog ((BinaryInput.inputCodec Γ d).encode q)=true ↔ q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label := by
  obtain ⟨fs,hout,_,hfs⟩ := hspec q
  rw [check,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [argument,queryTerms_encode,hout,PointBasisOutputMachine.declarations_encode,CoefficientPolynomialMachine.codes_ofFn]
  exact GroebnerMembershipMachine.check_correct (finiteMonomialIndex q.declarations.length d).symm
    (q.instance.vanishingIdeal label) fs hfs q.polynomial

omit [Fintype D] in
theorem check_correct (Γ : Language D) (label : D → ℚ) (prog : Bits → List PolynomialData)
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog) (bits : Bits) :
    check Γ d prog bits=true ↔ bits ∈ BinaryInput.membershipLanguage Γ d label := by
  cases hq:(BinaryInput.inputCodec Γ d).decode bits with
  | none =>
    have ht : check Γ d prog bits=true := by rw [check,InputValidationMachine.bitsCheck_eq,hq]; rfl
    exact iff_of_true ht (BinaryInput.malformed_mem_membershipLanguage Γ d label bits hq)
  | some q =>
    have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp hq
    rw [he,check_encode_correct Γ label prog hspec,BinaryInput.encode_mem_membershipLanguage]

omit [Fintype D] in
theorem membership_inP_of_program (Γ : Language D) (label : D → ℚ) (prog : Bits → List PolynomialData)
    (htime : PolynomialTime bitsEncoding polynomialsEncoding prog)
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog) :
    InP (BinaryInput.membershipLanguage Γ d label) := by
  obtain ⟨htime⟩ := htime
  exact ⟨check Γ d prog,⟨computableInPolyTime Γ d prog htime⟩,check_correct Γ label prog hspec⟩

theorem generatedSpec_toVanishing [DecidableEq D] [Nonempty D]
    {Γ : Language D} {label : D → ℚ} {prog : Bits → List PolynomialData}
    (hspec : SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d prog)
    (hlabel : Function.Injective label) : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog := by
  intro q
  obtain ⟨selected,hout,hlen,hselected⟩ := hspec q
  refine ⟨selected,hout,hlen,?_⟩
  intro f
  rw [generatedIdeal_eq_vanishingIdeal q.instance label hlabel] at hselected
  exact hselected f

theorem generated_membership_inP_of_program [DecidableEq D] [Nonempty D] (Γ : Language D) (label : D → ℚ)
    (hlabel : Function.Injective label) (prog : Bits → List PolynomialData)
    (htime : PolynomialTime bitsEncoding polynomialsEncoding prog)
    (hspec : SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d prog) :
    InP (BinaryInput.generatedMembershipLanguage Γ d label) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hlabel]
  exact membership_inP_of_program Γ label prog htime (generatedSpec_toVanishing hspec hlabel)

theorem spanFailure_program_implies_PEqualsNP [DecidableEq D] [Nonempty D] (Γ : Language D)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hspan : ¬SpanCondition Γ d label)
    (prog : Bits → List PolynomialData) (htime : PolynomialTime bitsEncoding polynomialsEncoding prog)
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog) : PEqualsNP :=
  (NegativeDichotomy.spanFailure_coNPComplete Γ d enumeration label hspan).inP_implies_PEqualsNP
    (membership_inP_of_program Γ label prog htime hspec)

theorem spanFailure_generated_program_implies_PEqualsNP [DecidableEq D] [Nonempty D] (Γ : Language D)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : ¬SpanCondition Γ d label)
    (prog : Bits → List PolynomialData) (htime : PolynomialTime bitsEncoding polynomialsEncoding prog)
    (hspec : SpanConditionGroebnerOutputs.GeneratedTruncatedGroebnerSpec Γ label d prog) : PEqualsNP :=
  spanFailure_program_implies_PEqualsNP Γ enumeration label hspan prog htime (generatedSpec_toVanishing hspec hlabel)

end ImpDichotomy.Complexity.GroebnerMembershipComplexity

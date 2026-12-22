import ImpDichotomy.Complexity.GroebnerDichotomy
import ImpDichotomy.Complexity.MachineUnboundedEncoder

/-! # Gröbner programs on the original CSP-instance input format

The degree-zero CSP codec may carry an ignored constant query. An actual
parser/clear/writer removes it. Its output is simultaneously the canonical
zero-query encoding at every fixed degree. Thus the positive and negative
Gröbner results apply to instance-only algorithms, independently of the IMP
query supplied to the final membership decider.
-/

namespace ImpDichotomy.Complexity.InstanceGroebnerComplexity

open Turing Computability MachineComposition Algorithm LinearAlgebra SparseCoefficientMachine

variable {D : Type} [Fintype D] {d : ℕ}

def zeroInputAt (targetDegree : ℕ) {sourceDegree : ℕ} {Γ : Language D} (q : Input Γ sourceDegree) : Input Γ targetDegree :=
  ⟨q.declarations,q.constraints,⟨[]⟩⟩

def clearBits (bits : Bits) : Bits := BinaryInput.Unbounded.inputCodec.encode
  (PinnedSolverMachine.clear ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))))

noncomputable def clearBitsComputableInPolyTime : TM2ComputableInPolyTime bitsEncoding bitsEncoding clearBits := by
  have hp := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  exact MachineComposition.comp (MachineComposition.comp hp PinnedSolverMachine.clearComputableInPolyTime)
    UnboundedEncoderMachine.computableInPolyTime

omit [Fintype D] in
theorem clearBits_encode (targetDegree : ℕ) {sourceDegree : ℕ} {Γ : Language D} (q : Input Γ sourceDegree) :
    clearBits ((BinaryInput.inputCodec Γ sourceDegree).encode q)=
      (BinaryInput.inputCodec Γ targetDegree).encode (zeroInputAt targetDegree q) := by
  rw [clearBits,BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  exact (BinaryInput.Unbounded.input_encode_erase Γ targetDegree (zeroInputAt targetDegree q)).symm

def InstanceTruncatedGroebnerSpec (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (prog : Bits → List PolynomialData) : Prop :=
  ∀ q : Input Γ 0, ∃ selected : List (SparsePolynomial (Fin q.declarations.length) d),
    prog ((BinaryInput.inputCodec Γ 0).encode q)=selected.map TaylorIdealPolynomialMachine.erasePolynomial ∧
    selected.length≤(q.declarations.length+d).choose d ∧
    ∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ selected.map SparsePolynomial.toMvPolynomial ↔
        f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex (q.instance.vanishingIdeal label) ∧ f.totalDegree≤d

def GeneratedInstanceTruncatedGroebnerSpec [DecidableEq D] (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (prog : Bits → List PolynomialData) : Prop :=
  ∀ q : Input Γ 0, ∃ selected : List (SparsePolynomial (Fin q.declarations.length) d),
    prog ((BinaryInput.inputCodec Γ 0).encode q)=selected.map TaylorIdealPolynomialMachine.erasePolynomial ∧
    selected.length≤(q.declarations.length+d).choose d ∧
    ∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ selected.map SparsePolynomial.toMvPolynomial ↔
        f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex (q.instance.generatedIdeal label) ∧ f.totalDegree≤d

def clearedProgram (prog : Bits → List PolynomialData) (bits : Bits) : List PolynomialData := prog (clearBits bits)

noncomputable def clearedProgramComputableInPolyTime (prog : Bits → List PolynomialData)
    (htime : TM2ComputableInPolyTime bitsEncoding polynomialsEncoding prog) :
    TM2ComputableInPolyTime bitsEncoding polynomialsEncoding (clearedProgram prog) :=
  MachineComposition.comp clearBitsComputableInPolyTime htime

omit [Fintype D] in
theorem fullSpec_toInstance {Γ : Language D} {label : D → ℚ} {prog : Bits → List PolynomialData}
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d prog) :
    InstanceTruncatedGroebnerSpec Γ label d (clearedProgram prog) := by
  intro q
  obtain ⟨selected,hout,hlen,hselected⟩ := hspec (zeroInputAt d q)
  refine ⟨selected,?_,hlen,hselected⟩
  rw [clearedProgram,clearBits_encode d q]
  exact hout

omit [Fintype D] in
theorem instanceSpec_toFull {Γ : Language D} {label : D → ℚ} {prog : Bits → List PolynomialData}
    (hspec : InstanceTruncatedGroebnerSpec Γ label d prog) :
    SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d (clearedProgram prog) := by
  intro q
  obtain ⟨selected,hout,hlen,hselected⟩ := hspec (zeroInputAt 0 q)
  refine ⟨selected,?_,hlen,hselected⟩
  rw [clearedProgram,clearBits_encode 0 q]
  exact hout

theorem GeneratedInstanceTruncatedGroebnerSpec.vanishing [DecidableEq D] [Nonempty D]
    {Γ : Language D} {label : D → ℚ} {prog : Bits → List PolynomialData}
    (hspec : GeneratedInstanceTruncatedGroebnerSpec Γ label d prog) (hlabel : Function.Injective label) :
    InstanceTruncatedGroebnerSpec Γ label d prog := by
  intro q
  obtain ⟨selected,hout,hlen,hselected⟩ := hspec q
  refine ⟨selected,hout,hlen,?_⟩
  intro f
  rw [generatedIdeal_eq_vanishingIdeal q.instance label hlabel] at hselected
  exact hselected f

theorem InstanceTruncatedGroebnerSpec.generated [DecidableEq D] [Nonempty D]
    {Γ : Language D} {label : D → ℚ} {prog : Bits → List PolynomialData}
    (hspec : InstanceTruncatedGroebnerSpec Γ label d prog) (hlabel : Function.Injective label) :
    GeneratedInstanceTruncatedGroebnerSpec Γ label d prog := by
  intro q
  obtain ⟨selected,hout,hlen,hselected⟩ := hspec q
  refine ⟨selected,hout,hlen,?_⟩
  intro f
  rw [generatedIdeal_eq_vanishingIdeal q.instance label hlabel]
  exact hselected f

omit [Fintype D] in
theorem membership_inP_of_instance_program (Γ : Language D) (label : D → ℚ) (prog : Bits → List PolynomialData)
    (htime : PolynomialTime bitsEncoding polynomialsEncoding prog) (hspec : InstanceTruncatedGroebnerSpec Γ label d prog) :
    InP (BinaryInput.membershipLanguage Γ d label) := by
  obtain ⟨htime⟩ := htime
  exact GroebnerMembershipComplexity.membership_inP_of_program Γ label (clearedProgram prog)
    ⟨clearedProgramComputableInPolyTime prog htime⟩ (instanceSpec_toFull hspec)

theorem spanFailure_instance_program_implies_PEqualsNP [DecidableEq D] [Nonempty D] (Γ : Language D)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hspan : ¬SpanCondition Γ d label)
    (prog : Bits → List PolynomialData) (htime : PolynomialTime bitsEncoding polynomialsEncoding prog)
    (hspec : InstanceTruncatedGroebnerSpec Γ label d prog) : PEqualsNP :=
  (NegativeDichotomy.spanFailure_coNPComplete Γ d enumeration label hspan).inP_implies_PEqualsNP
    (membership_inP_of_instance_program Γ label prog htime hspec)

theorem spanFailure_generated_instance_program_implies_PEqualsNP [DecidableEq D] [Nonempty D] (Γ : Language D)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : ¬SpanCondition Γ d label)
    (prog : Bits → List PolynomialData) (htime : PolynomialTime bitsEncoding polynomialsEncoding prog)
    (hspec : GeneratedInstanceTruncatedGroebnerSpec Γ label d prog) : PEqualsNP :=
  spanFailure_instance_program_implies_PEqualsNP Γ enumeration label hspan prog htime (hspec.vanishing hlabel)

theorem exists_instance_program_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ prog : Bits → List PolynomialData, PolynomialTime bitsEncoding polynomialsEncoding prog ∧
      InstanceTruncatedGroebnerSpec Γ label d prog := by
  obtain ⟨prog,⟨htime⟩,hspec⟩ := SpanConditionGroebnerOutputs.exists_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨clearedProgram prog,⟨clearedProgramComputableInPolyTime prog htime⟩,fullSpec_toInstance hspec⟩

theorem span_iff_exists_generated_instance_program_of_taylorCSP_inP [DecidableEq D] [Nonempty D]
    (Γ : Language D) (enumeration : D ≃ Fin k) (label : D → ℚ) (hlabel : Function.Injective label) (hclasses : ¬PEqualsNP)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    SpanCondition Γ d label ↔ ∃ prog : Bits → List PolynomialData,
      PolynomialTime bitsEncoding polynomialsEncoding prog ∧ GeneratedInstanceTruncatedGroebnerSpec Γ label d prog := by
  constructor
  · intro hspan
    obtain ⟨prog,htime,hspec⟩ := exists_instance_program_of_taylorCSP_inP Γ label hspan hCSP
    exact ⟨prog,htime,hspec.generated hlabel⟩
  · rintro ⟨prog,htime,hspec⟩
    by_contra hspan
    exact hclasses (spanFailure_generated_instance_program_implies_PEqualsNP Γ enumeration label hlabel hspan prog htime hspec)

end ImpDichotomy.Complexity.InstanceGroebnerComplexity

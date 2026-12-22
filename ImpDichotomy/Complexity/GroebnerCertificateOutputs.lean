import ImpDichotomy.Complexity.GroebnerCertificateCorrectness
import ImpDichotomy.Complexity.InstanceGroebnerComplexity

/-! # Actual binary degree-bounded Gröbner certificates

For every valid input the flag decides ideal membership. On success the
output contains one sparse h_i per supplied Gröbner polynomial, with the
literal identity f=Σ h_i*g_i and deg(h_i*g_i)≤d. The basis may be computed
from the instance-only CSP codec by the checked query-clearing adapter.
-/

namespace ImpDichotomy.Complexity.GroebnerCertificateOutputs

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine SparseCoefficientMachine

variable {D : Type} [Fintype D] {d : ℕ}

def CertificateSpec (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (basis : Bits → List PolynomialData) (cert : Bits → Bool × List PolynomialData) : Prop :=
  ∀ q : Input Γ d,
    ((cert ((BinaryInput.inputCodec Γ d).encode q)).1=true ↔ q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label) ∧
    ((cert ((BinaryInput.inputCodec Γ d).encode q)).1=true →
      ∃ (gs : List (SparsePolynomial (Fin q.declarations.length) d))
        (hs : Fin gs.length → SparsePolynomial (Fin q.declarations.length) d),
        basis ((BinaryInput.inputCodec Γ d).encode q)=gs.map TaylorIdealPolynomialMachine.erasePolynomial ∧
        cert ((BinaryInput.inputCodec Γ d).encode q)=(true,List.ofFn (fun i => TaylorIdealPolynomialMachine.erasePolynomial (hs i))) ∧
        q.polynomial.toMvPolynomial=∑ i : Fin gs.length,(hs i).toMvPolynomial*(gs.get i).toMvPolynomial ∧
        ∀ i,((hs i).toMvPolynomial*(gs.get i).toMvPolynomial).totalDegree≤d)

def GeneratedCertificateSpec [DecidableEq D] (Γ : Language D) (label : D → ℚ) (d : ℕ)
    (basis : Bits → List PolynomialData) (cert : Bits → Bool × List PolynomialData) : Prop :=
  ∀ q : Input Γ d,
    ((cert ((BinaryInput.inputCodec Γ d).encode q)).1=true ↔ q.polynomial.toMvPolynomial ∈ q.instance.generatedIdeal label) ∧
    ((cert ((BinaryInput.inputCodec Γ d).encode q)).1=true →
      ∃ (gs : List (SparsePolynomial (Fin q.declarations.length) d))
        (hs : Fin gs.length → SparsePolynomial (Fin q.declarations.length) d),
        basis ((BinaryInput.inputCodec Γ d).encode q)=gs.map TaylorIdealPolynomialMachine.erasePolynomial ∧
        cert ((BinaryInput.inputCodec Γ d).encode q)=(true,List.ofFn (fun i => TaylorIdealPolynomialMachine.erasePolynomial (hs i))) ∧
        q.polynomial.toMvPolynomial=∑ i : Fin gs.length,(hs i).toMvPolynomial*(gs.get i).toMvPolynomial ∧
        ∀ i,((hs i).toMvPolynomial*(gs.get i).toMvPolynomial).totalDegree≤d)

def certificate (Γ : Language D) (d : ℕ) (basis : Bits → List PolynomialData) (bits : Bits) : Bool × List PolynomialData :=
  if InputValidationMachine.bitsCheck Γ d bits then
    GroebnerCertificateMachine.certificate d (GroebnerMembershipComplexity.argument d basis bits) else (false,[])

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) (basis : Bits → List PolynomialData)
    (htime : TM2ComputableInPolyTime bitsEncoding polynomialsEncoding basis) :
    TM2ComputableInPolyTime bitsEncoding GroebnerCertificateMachine.resultEncoding (certificate Γ d basis) := by
  have hy:=MachineComposition.comp (GroebnerMembershipComplexity.argumentComputableInPolyTime d basis htime)
    (GroebnerCertificateMachine.computableInPolyTime d)
  have h:=ConditionalMachine.branchComputableInPolyTime bitsEncoding GroebnerCertificateMachine.resultEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hy
    (constantEncodedComputableInPolyTime bitsEncoding GroebnerCertificateMachine.resultEncoding (false,[]))
  simpa only [Function.comp_def,certificate] using h

omit [Fintype D] in
theorem certificate_spec (Γ : Language D) (label : D → ℚ) (basis : Bits → List PolynomialData)
    (hspec : SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d basis) :
    CertificateSpec Γ label d basis (certificate Γ d basis) := by
  intro q
  obtain ⟨gs,hbasis,_,hgs⟩:=hspec q
  let e:=(finiteMonomialIndex q.declarations.length d).symm
  have hraw : gs.map TaylorIdealPolynomialMachine.erasePolynomial=
      List.ofFn (fun i : Fin gs.length => (gs.get i).terms.map IndexedPolynomialMachine.prepareTerm) := by
    simpa only [List.get_eq_getElem,TaylorIdealPolynomialMachine.erasePolynomial] using
      (List.ofFn_getElem_eq_map gs TaylorIdealPolynomialMachine.erasePolynomial).symm
  have hout : certificate Γ d basis ((BinaryInput.inputCodec Γ d).encode q)=
      GroebnerCertificateMachine.certificate d (q.polynomial.terms.map IndexedPolynomialMachine.prepareTerm,
        (List.ofFn (fun i : Fin gs.length => (gs.get i).terms.map IndexedPolynomialMachine.prepareTerm),catalogue e)) := by
    rw [certificate,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
    simp only [Option.isSome_some,if_true]
    rw [GroebnerMembershipComplexity.argument,GroebnerMembershipComplexity.queryTerms_encode,hbasis,hraw,
      PointBasisOutputMachine.declarations_encode,CoefficientPolynomialMachine.codes_ofFn]
    rfl
  have htyped : ∀ f : MvPolynomial (Fin q.declarations.length) ℚ,
      f ∈ (List.ofFn gs.get).map SparsePolynomial.toMvPolynomial ↔
        f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex (q.instance.vanishingIdeal label) ∧ f.totalDegree≤d := by
    simpa only [List.ofFn_get] using hgs
  have hne (i : Fin gs.length) : (gs.get i).toMvPolynomial≠0 :=
    ((hgs _).mp (List.mem_map.mpr ⟨gs.get i,List.get_mem _ _,rfl⟩)).1.2.1
  refine ⟨?_,?_⟩
  · rw [hout]
    exact GroebnerCertificateMachine.certificate_flag_iff e (q.instance.vanishingIdeal label) gs.get htyped q.polynomial
  · intro h
    rw [hout] at h
    obtain ⟨hs,hcert,hidentity,hdegree⟩:=GroebnerCertificateMachine.certificate_sound e gs.get hne q.polynomial h
    exact ⟨gs,hs,hbasis,hout.trans hcert,hidentity,hdegree⟩

theorem CertificateSpec.generated [DecidableEq D] [Nonempty D] {Γ : Language D} {label : D → ℚ}
    {basis : Bits → List PolynomialData} {cert : Bits → Bool × List PolynomialData}
    (hspec : CertificateSpec Γ label d basis cert) (hlabel : Function.Injective label) :
    GeneratedCertificateSpec Γ label d basis cert := by
  intro q
  rw [generatedIdeal_eq_vanishingIdeal q.instance label hlabel]
  exact hspec q

theorem exists_basis_and_certificate_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ (basis : Bits → List PolynomialData) (cert : Bits → Bool × List PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding GroebnerCertificateMachine.resultEncoding cert ∧
      SpanConditionGroebnerOutputs.TruncatedGroebnerSpec Γ label d basis ∧ CertificateSpec Γ label d basis cert := by
  obtain ⟨basis,⟨htime⟩,hspec⟩:=SpanConditionGroebnerOutputs.exists_program_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨basis,certificate Γ d basis,⟨htime⟩,⟨computableInPolyTime Γ d basis htime⟩,hspec,certificate_spec Γ label basis hspec⟩

theorem exists_instance_basis_and_certificate_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ (basis : Bits → List PolynomialData) (cert : Bits → Bool × List PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding GroebnerCertificateMachine.resultEncoding cert ∧
      InstanceGroebnerComplexity.InstanceTruncatedGroebnerSpec Γ label d basis ∧
      CertificateSpec Γ label d (InstanceGroebnerComplexity.clearedProgram basis) cert := by
  obtain ⟨basis,⟨htime⟩,hspec⟩:=InstanceGroebnerComplexity.exists_instance_program_of_taylorCSP_inP Γ label hspan hCSP
  let full:=InstanceGroebnerComplexity.clearedProgram basis
  have hfull:=InstanceGroebnerComplexity.clearedProgramComputableInPolyTime basis htime
  have hfullspec:=InstanceGroebnerComplexity.instanceSpec_toFull hspec
  exact ⟨basis,certificate Γ d full,⟨htime⟩,⟨computableInPolyTime Γ d full hfull⟩,hspec,certificate_spec Γ label full hfullspec⟩

theorem exists_generated_instance_basis_and_certificate_of_taylorCSP_inP [DecidableEq D] [Nonempty D]
    (Γ : Language D) (label : D → ℚ) (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ (basis : Bits → List PolynomialData) (cert : Bits → Bool × List PolynomialData),
      PolynomialTime bitsEncoding polynomialsEncoding basis ∧
      PolynomialTime bitsEncoding GroebnerCertificateMachine.resultEncoding cert ∧
      InstanceGroebnerComplexity.GeneratedInstanceTruncatedGroebnerSpec Γ label d basis ∧
      GeneratedCertificateSpec Γ label d (InstanceGroebnerComplexity.clearedProgram basis) cert := by
  obtain ⟨basis,cert,hbasis,hcert,hspec,hcertspec⟩:=exists_instance_basis_and_certificate_of_taylorCSP_inP Γ label hspan hCSP
  exact ⟨basis,cert,hbasis,hcert,hspec.generated hlabel,hcertspec.generated hlabel⟩

end ImpDichotomy.Complexity.GroebnerCertificateOutputs

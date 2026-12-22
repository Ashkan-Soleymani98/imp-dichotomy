import ImpDichotomy.Complexity.MachineRawVerifier
import ImpDichotomy.Complexity.MachineCertificateDecoder
import ImpDichotomy.Complexity.MachineOptionSome
import ImpDichotomy.Complexity.MachineVerifierInputs

/-!
# Unconditional binary-time coNP membership

The actual input parser, certificate decoder, constraint checker and rational
evaluator are composed into a machine on the original binary pair encoding.
The decoder's success flag is retained: a malformed certificate must not be
replaced by a successful empty assignment on a zero-variable query.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace BinaryVerifierMachine

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

noncomputable def verify (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k)
    (label : D → ℚ) (pair : Bits × Bits) : Bool :=
  let decoded := CertificateChunkMachine.decode enumeration pair.2
  decoded.isSome && RawVerifierMachine.bitsVerifier Γ d
    (fun a => RationalCoefficient.ofRat (label a)) (pair.1, decoded.getD [])

noncomputable def productComputableInPolyTime (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding bitsEncoding)
      finEncodingBoolBool (verify Γ d enumeration label) := by
  let eV := IndexedConstraintMachine.valuesEncoding (D := D)
  have hi := productFirstTotalComputableInPolyTime bitsEncoding bitsEncoding
  have hc := productSecondTotalComputableInPolyTime bitsEncoding bitsEncoding
  have hd := MachineComposition.comp hc (CertificateChunkMachine.computableInPolyTime enumeration)
  have hs := MachineComposition.comp hd (optionIsSomeComputableInPolyTime eV)
  have hv := MachineComposition.comp hd (optionGetDComputableInPolyTime eV [])
  have hr := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hv)
    (RawVerifierMachine.bitsComputableInPolyTime Γ d (fun a => RationalCoefficient.ofRat (label a)))
  simpa only [Function.comp_def, verify] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hr)
    BooleanListMachine.andComputableInPolyTime

theorem verify_eq (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k)
    (label : D → ℚ) (input certificate : Bits) :
    verify Γ d enumeration label (input, certificate) =
      binaryNonmembershipVerifier (Γ := Γ) (d := d) enumeration label input certificate := by
  unfold verify
  dsimp only
  rw [RawVerifierMachine.bitsVerifier_eq]
  have hlabel : (fun a => (RationalCoefficient.ofRat (label a)).value) = label := by
    funext a
    exact RationalCoefficient.value_ofRat (label a)
  rw [hlabel]
  cases hq : (BinaryInput.inputCodec Γ d).decode input with
  | none => simp [binaryNonmembershipVerifier, hq]
  | some q =>
    simp only [binaryNonmembershipVerifier, hq]
    rw [← CertificateChunkMachine.decodeLengthChecked_eq enumeration q.declarations.length certificate]
    cases hc : CertificateChunkMachine.decode enumeration certificate with
    | none => simp [CertificateChunkMachine.decodeLengthChecked, hc]
    | some values =>
      by_cases hlen : values.length = q.declarations.length
      · simp [CertificateChunkMachine.decodeLengthChecked, hc, hlen]
      · simp [CertificateChunkMachine.decodeLengthChecked, hc, hlen, nonmembershipVerifier]

/-- An actual machine and polynomial bound for the original bit verifier. -/
noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) :
    TM2ComputableInPolyTime pairEncoding finEncodingBoolBool
      (fun xy : Bits × Bits => binaryNonmembershipVerifier (Γ := Γ) (d := d)
        enumeration label xy.1 xy.2) := by
  have h := MachineComposition.comp VerifierInputsMachine.computableInPolyTime
    (productComputableInPolyTime Γ d enumeration label)
  have heq : verify Γ d enumeration label =
      (fun xy : Bits × Bits => binaryNonmembershipVerifier (Γ := Γ) (d := d)
        enumeration label xy.1 xy.2) := by
    funext xy
    exact verify_eq Γ d enumeration label xy.1 xy.2
  simpa only [Function.comp_id, heq] using h

end BinaryVerifierMachine

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

/-- Nonmembership has polynomially bounded certificates checked in actual
binary machine polynomial time, without a verifier-runtime premise. -/
theorem nonmembershipLanguage_inNP (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) :
    InNP (BinaryInput.nonmembershipLanguage Γ d label) :=
  nonmembershipLanguage_inNP_of_verifier_polynomialTime enumeration label
    ⟨BinaryVerifierMachine.computableInPolyTime Γ d enumeration label⟩

/-- Ideal-vanishing membership belongs to genuine binary-time coNP for every
fixed finite language, domain, degree and rational labeling. -/
theorem membershipLanguage_inCoNP (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) :
    InCoNP (BinaryInput.membershipLanguage Γ d label) :=
  membershipLanguage_inCoNP_of_verifier_polynomialTime enumeration label
    ⟨BinaryVerifierMachine.computableInPolyTime Γ d enumeration label⟩

end ImpDichotomy.Complexity

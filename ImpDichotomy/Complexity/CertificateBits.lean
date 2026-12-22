import ImpDichotomy.Complexity.InputCodec
import ImpDichotomy.Complexity.Verifier

/-!
# Bit-string nonmembership certificates

The complete binary input parser and the fixed-width certificate decoder feed
the executable verifier. Its acceptance is proved equivalent to the encoded
nonmembership language, with a linear certificate bit bound for every accepted
input encoding, including noncanonical but successfully decoded bit strings.

This module isolates the machine polynomial-time premise of the final bridge.
`MachineBinaryVerifier.lean` constructs that certificate and discharges it.
-/

namespace ImpDichotomy.Complexity

variable {D : Type} {k : ℕ}

def decodeDomainTag (enumeration : D ≃ Fin k) (bits : Bits) : Option D :=
  enumeration.symm <$> (List.finRange k).find?
    (fun i => decide (domainTag enumeration (enumeration.symm i) = bits))

@[simp]
theorem decodeDomainTag_encode (enumeration : D ≃ Fin k) (a : D) :
    decodeDomainTag enumeration (domainTag enumeration a) = some a := by
  let predicate : Fin k → Bool :=
    fun i => decide (domainTag enumeration (enumeration.symm i) = domainTag enumeration a)
  have hne : (List.finRange k).find? predicate ≠ none := by
    intro h
    have hnone := List.find?_eq_none.mp h (enumeration a) (by simp)
    exact hnone (by simp [predicate])
  cases hp : (List.finRange k).find? predicate with
  | none => exact False.elim (hne hp)
  | some i =>
    have hi' : predicate i = true := List.find?_some hp
    have hi : domainTag enumeration (enumeration.symm i) = domainTag enumeration a :=
      of_decide_eq_true hi'
    have ha : enumeration.symm i = a := domainTag_injective enumeration hi
    change enumeration.symm <$> (List.finRange k).find? predicate = some a
    simp [hp, ha]

theorem domainTag_decodeDomainTag (enumeration : D ≃ Fin k) (bits : Bits) (a : D)
    (h : decodeDomainTag enumeration bits = some a) : domainTag enumeration a = bits := by
  cases hp : (List.finRange k).find?
      (fun i => decide (domainTag enumeration (enumeration.symm i) = bits)) with
  | none => simp [decodeDomainTag, hp] at h
  | some i =>
    have ha : enumeration.symm i = a := by simpa [decodeDomainTag, hp] using h
    have hi' : decide (domainTag enumeration (enumeration.symm i) = bits) = true :=
      List.find?_some (p := fun j : Fin k =>
        decide (domainTag enumeration (enumeration.symm j) = bits)) hp
    have hi : domainTag enumeration (enumeration.symm i) = bits :=
      of_decide_eq_true hi'
    simpa only [ha] using hi

/-- Decode exactly the specified number of fixed-width tags and reject trailing bits. -/
def decodeCertificate (enumeration : D ≃ Fin k) : ℕ → Bits → Option (List D)
  | 0, bits => if bits = [] then some [] else none
  | n + 1, bits => do
    let a ← decodeDomainTag enumeration (bits.take k)
    let tail ← decodeCertificate enumeration n (bits.drop k)
    pure (a :: tail)

@[simp]
theorem decodeCertificate_encode (enumeration : D ≃ Fin k) (certificate : List D) :
    decodeCertificate enumeration certificate.length (encodeCertificate enumeration certificate) =
      some certificate := by
  induction certificate with
  | nil => simp [decodeCertificate, encodeCertificate]
  | cons a rest ih =>
    simp [decodeCertificate, encodeCertificate, ih]

theorem decodeCertificate_sound (enumeration : D ≃ Fin k) (n : ℕ)
    (bits : Bits) (certificate : List D)
    (h : decodeCertificate enumeration n bits = some certificate) :
    certificate.length = n ∧ encodeCertificate enumeration certificate = bits := by
  induction n generalizing bits certificate with
  | zero =>
    by_cases hb : bits = []
    · subst bits
      have hc : certificate = [] := by simpa [decodeCertificate] using h.symm
      simp [hc, encodeCertificate]
    · simp [decodeCertificate, hb] at h
  | succ n ih =>
    cases ha : decodeDomainTag enumeration (bits.take k) with
    | none => simp [decodeCertificate, ha] at h
    | some a =>
      cases ht : decodeCertificate enumeration n (bits.drop k) with
      | none => simp [decodeCertificate, ha, ht] at h
      | some tail =>
        have hc : a :: tail = certificate := by simpa [decodeCertificate, ha, ht] using h
        subst certificate
        obtain ⟨hlen, hcode⟩ := ih (bits.drop k) tail ht
        refine ⟨by simp [hlen], ?_⟩
        rw [encodeCertificate, domainTag_decodeDomainTag enumeration (bits.take k) a ha,
          hcode, List.take_append_drop]

theorem decodeCertificate_length (enumeration : D ≃ Fin k) (n : ℕ)
    (bits : Bits) (certificate : List D)
    (h : decodeCertificate enumeration n bits = some certificate) :
    bits.length = k * n := by
  obtain ⟨hlen, hcode⟩ := decodeCertificate_sound enumeration n bits certificate h
  rw [← hcode, encodeCertificate_length, hlen]

theorem decodeCertificate_eq_none_of_length_ne (enumeration : D ≃ Fin k) (n : ℕ)
    (bits : Bits) (h : bits.length ≠ k * n) :
    decodeCertificate enumeration n bits = none := by
  cases hp : decodeCertificate enumeration n bits with
  | none => rfl
  | some values => exact False.elim (h (decodeCertificate_length enumeration n bits values hp))

def binaryNonmembershipVerifier [DecidableEq D] {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → ℚ) (input certificate : Bits) : Bool :=
  match (BinaryInput.inputCodec Γ d).decode input with
  | none => false
  | some q =>
    match decodeCertificate enumeration q.declarations.length certificate with
    | none => false
    | some values => nonmembershipVerifier label q values

theorem binaryNonmembershipVerifier_sound [DecidableEq D] {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → ℚ) (input certificate : Bits)
    (h : binaryNonmembershipVerifier (Γ := Γ) (d := d)
      enumeration label input certificate = true) :
    input ∈ BinaryInput.nonmembershipLanguage Γ d label := by
  cases hq : (BinaryInput.inputCodec Γ d).decode input with
  | none => simp [binaryNonmembershipVerifier, hq] at h
  | some q =>
    cases hc : decodeCertificate enumeration q.declarations.length certificate with
    | none => simp [binaryNonmembershipVerifier, hq, hc] at h
    | some values =>
      have hv : nonmembershipVerifier label q values = true := by
        simpa [binaryNonmembershipVerifier, hq, hc] using h
      exact ⟨q, hq, nonmembershipVerifier_sound label q hv⟩

theorem binaryNonmembershipVerifier_complete [DecidableEq D] {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → ℚ) (input : Bits)
    (h : input ∈ BinaryInput.nonmembershipLanguage Γ d label) :
    ∃ certificate : Bits, certificate.length ≤ k * input.length ∧
      binaryNonmembershipVerifier (Γ := Γ) (d := d) enumeration label input certificate = true := by
  obtain ⟨q, hq, hnonzero⟩ := h
  obtain ⟨values, hlen, haccept⟩ := nonmembershipVerifier_complete label q hnonzero
  refine ⟨encodeCertificate enumeration values, ?_, ?_⟩
  · rw [encodeCertificate_length, hlen]
    exact Nat.mul_le_mul_left k
      (BinaryInput.decoded_declarations_le_input_length Γ d input q hq)
  · simp [binaryNonmembershipVerifier, hq, ← hlen, decodeCertificate_encode, haccept]

/-- Every accepted certificate, not only the witness constructed by completeness,
has at most a fixed multiple of the input bit length. -/
theorem binaryNonmembershipVerifier_certificate_bound [DecidableEq D]
    {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k) (label : D → ℚ)
    (input certificate : Bits)
    (h : binaryNonmembershipVerifier (Γ := Γ) (d := d)
      enumeration label input certificate = true) :
    certificate.length ≤ k * input.length := by
  cases hq : (BinaryInput.inputCodec Γ d).decode input with
  | none => simp [binaryNonmembershipVerifier, hq] at h
  | some q =>
    cases hc : decodeCertificate enumeration q.declarations.length certificate with
    | none => simp [binaryNonmembershipVerifier, hq, hc] at h
    | some values =>
      rw [decodeCertificate_length enumeration q.declarations.length certificate values hc]
      exact Nat.mul_le_mul_left k
        (BinaryInput.decoded_declarations_le_input_length Γ d input q hq)

theorem binaryNonmembershipVerifier_iff [DecidableEq D] {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → ℚ) (input : Bits) :
    input ∈ BinaryInput.nonmembershipLanguage Γ d label ↔
      ∃ certificate : Bits, certificate.length ≤ k * input.length ∧
        binaryNonmembershipVerifier (Γ := Γ) (d := d) enumeration label input certificate = true := by
  constructor
  · exact binaryNonmembershipVerifier_complete enumeration label input
  · rintro ⟨certificate, _, haccept⟩
    exact binaryNonmembershipVerifier_sound enumeration label input certificate haccept

/-- The one remaining computational premise for this NP-membership bridge is
a genuine machine polynomial-time certificate for the concrete bit verifier. -/
theorem nonmembershipLanguage_inNP_of_verifier_polynomialTime
    [DecidableEq D] {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hpoly : PolynomialTime pairEncoding Computability.finEncodingBoolBool
      (fun xy : Bits × Bits => binaryNonmembershipVerifier (Γ := Γ) (d := d)
        enumeration label xy.1 xy.2)) :
    InNP (BinaryInput.nonmembershipLanguage Γ d label) := by
  refine ⟨Polynomial.C k * Polynomial.X,
    (fun xy => binaryNonmembershipVerifier (Γ := Γ) (d := d)
      enumeration label xy.1 xy.2), hpoly, ?_⟩
  intro input
  simpa using binaryNonmembershipVerifier_iff enumeration label input

theorem membershipLanguage_inCoNP_of_verifier_polynomialTime
    [DecidableEq D] {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → ℚ)
    (hpoly : PolynomialTime pairEncoding Computability.finEncodingBoolBool
      (fun xy : Bits × Bits => binaryNonmembershipVerifier (Γ := Γ) (d := d)
        enumeration label xy.1 xy.2)) :
    InCoNP (BinaryInput.membershipLanguage Γ d label) := by
  simpa only [InCoNP, BinaryInput.membershipLanguage, compl_compl] using
    nonmembershipLanguage_inNP_of_verifier_polynomialTime enumeration label hpoly

end ImpDichotomy.Complexity

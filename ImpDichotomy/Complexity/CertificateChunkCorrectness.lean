import ImpDichotomy.Complexity.CertificateChunkFilter

namespace ImpDichotomy.Complexity.CertificateChunkMachine

variable {D : Type} {k : ℕ} (enumeration : D ≃ Fin k)

/-- Decode all complete fixed-width one-hot tags, without a declaration count. -/
def decode (bits : Bits) : Option (List D) := (filter enumeration).run bits

@[simp] theorem decode_nil : decode enumeration [] = some [] := rfl

theorem decode_zero {D : Type} (enumeration : D ≃ Fin 0) (bits : Bits) :
    decode enumeration bits = if bits = [] then some [] else none := by
  cases bits with
  | nil => rfl
  | cons bit bits =>
    change (filter enumeration).runFrom (initial 0) (bit :: bits) = none
    rw [FiniteFilter.runFrom_cons]
    change (fun word => word) <$> (filter enumeration).runFrom (emptyPending 0, true) bits = none
    rw [from_bad]
    rfl

theorem decode_chunk (hpositive : 0 < k) (chunk rest : Bits) (hlength : chunk.length = k) :
    decode enumeration (chunk ++ rest) =
      match decodeDomainTag enumeration chunk with
      | none => none
      | some a => List.cons a <$> decode enumeration rest := by
  have h := from_chunk enumeration (emptyPending k) chunk rest
    (by simpa only [emptyPending, List.length_nil] using hpositive)
    (by simpa only [emptyPending, List.nil_append] using hlength)
  simpa only [emptyPending, List.nil_append, initial, decode, FiniteFilter.run, FiniteFilter.runFrom] using h

theorem decode_partial (bits : Bits) (hshort : bits.length < k) (hnonempty : bits ≠ []) :
    decode enumeration bits = none := by
  have h := from_short enumeration (emptyPending k) bits
    (by simpa only [emptyPending, List.nil_append] using hshort)
  simpa only [emptyPending, List.nil_append, hnonempty, if_false, initial, decode,
    FiniteFilter.run, FiniteFilter.runFrom] using h

@[simp] theorem decode_encode (values : List D) :
    decode enumeration (encodeCertificate enumeration values) = some values := by
  induction values with
  | nil => rfl
  | cons a values ih =>
    have hpositive : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (enumeration a).isLt
    rw [encodeCertificate, decode_chunk enumeration hpositive _ _ (domainTag_length enumeration a),
      decodeDomainTag_encode, ih]
    rfl

theorem decode_sound (bits : Bits) (values : List D) (h : decode enumeration bits = some values) :
    encodeCertificate enumeration values = bits := by
  by_cases hzero : k = 0
  · subst k
    rw [decode_zero] at h
    split_ifs at h with hnil
    · subst bits
      have hvalues : values = [] := by simpa using h.symm
      simp [hvalues, encodeCertificate]
  have hpositive : 0 < k := Nat.pos_of_ne_zero hzero
  induction hn : bits.length using Nat.strong_induction_on generalizing bits values with
  | h size ih =>
    by_cases hnil : bits = []
    · subst bits
      have hvalues : values = [] := by simpa using h.symm
      simp [hvalues, encodeCertificate]
    by_cases hshort : bits.length < k
    · rw [decode_partial enumeration bits hshort hnil] at h
      contradiction
    have hlong : k ≤ bits.length := by omega
    have hchunkLength : (bits.take k).length = k := by simp [List.length_take, Nat.min_eq_left hlong]
    have hc := decode_chunk enumeration hpositive (bits.take k) (bits.drop k) hchunkLength
    rw [List.take_append_drop] at hc
    cases htag : decodeDomainTag enumeration (bits.take k) with
    | none => rw [htag] at hc; rw [hc] at h; contradiction
    | some a =>
      rw [htag] at hc
      cases htail : decode enumeration (bits.drop k) with
      | none => rw [htail] at hc; rw [hc] at h; contradiction
      | some tail =>
        rw [hc, htail] at h
        change some (a :: tail) = some values at h
        have hvalues : a :: tail = values := Option.some.inj h
        subst values
        have hdrop : (bits.drop k).length < size := by rw [List.length_drop]; omega
        have hsound := ih (bits.drop k).length hdrop (bits.drop k) tail htail rfl
        rw [encodeCertificate, domainTag_decodeDomainTag enumeration (bits.take k) a htag,
          hsound, List.take_append_drop]

def decodeLengthChecked (n : ℕ) (bits : Bits) : Option (List D) := do
  let values ← decode enumeration bits
  if values.length = n then some values else none

theorem decodeLengthChecked_eq (n : ℕ) (bits : Bits) :
    decodeLengthChecked enumeration n bits = decodeCertificate enumeration n bits := by
  have hiff (values : List D) : decodeLengthChecked enumeration n bits = some values ↔
      decodeCertificate enumeration n bits = some values := by
    constructor
    · intro h
      cases hd : decode enumeration bits with
      | none => simp [decodeLengthChecked, hd] at h
      | some decoded =>
        by_cases hlen : decoded.length = n
        · have hvalues : decoded = values := by simpa [decodeLengthChecked, hd, hlen] using h
          subst values
          rw [← decode_sound enumeration bits decoded hd, ← hlen]
          exact decodeCertificate_encode enumeration decoded
        · simp [decodeLengthChecked, hd, hlen] at h
    · intro h
      obtain ⟨hlen, hcode⟩ := decodeCertificate_sound enumeration n bits values h
      rw [← hcode]
      simp [decodeLengthChecked, decode_encode, hlen]
  cases hd : decodeLengthChecked enumeration n bits with
  | none =>
    cases hc : decodeCertificate enumeration n bits with
    | none => rfl
    | some values => have h := (hiff values).mpr hc; rw [hd] at h; contradiction
  | some values => exact (hiff values).mp hd |>.symm

end ImpDichotomy.Complexity.CertificateChunkMachine

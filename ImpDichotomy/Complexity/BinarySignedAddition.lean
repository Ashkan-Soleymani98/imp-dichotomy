import ImpDichotomy.Complexity.MachineIntEncoding

/-!
# Finite carry and borrow arithmetic for signed addition

The underflow word from subtraction is negated at its existing bit width.
This is a scan of its digits with one Boolean carry; normalization removes
high zero bits after the scan.
-/

namespace ImpDichotomy.Complexity

open Computability

namespace IntAddMachine

open NatSubtractMachine

def negateBits : Bool → Bits → Bits × Bool
  | carry, [] => ([], carry)
  | carry, bit :: rest =>
      let result := negateBits (carry && !bit) rest
      ((if carry then bit else !bit) :: result.1, result.2)

@[simp] theorem negateBits_length (carry : Bool) (word : Bits) :
    (negateBits carry word).1.length = word.length := by
  induction word generalizing carry with
  | nil => rfl
  | cons bit rest ih => simp [negateBits, ih]

theorem negate_bit_identity (carry bit : Bool) :
    (if carry then bit else !bit).toNat + bit.toNat +
      2 * (carry && !bit).toNat = 1 + carry.toNat := by
  cases carry <;> cases bit <;> decide

theorem negateBits_identity (carry : Bool) (word : Bits) :
    (value (negateBits carry word).1 : ℤ) + value word +
      (2 : ℤ)^word.length * (negateBits carry word).2.toNat =
        (2 : ℤ)^word.length - 1 + carry.toNat := by
  induction word generalizing carry with
  | nil => simp [negateBits, value]
  | cons bit rest ih =>
    have h := ih (carry && !bit)
    have hb : ((if carry then bit else !bit).toNat : ℤ) + bit.toNat +
        2 * (carry && !bit).toNat = 1 + carry.toNat := by
      exact_mod_cast negate_bit_identity carry bit
    simp only [negateBits, value, List.length_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, pow_succ] at h hb ⊢
    nlinarith only [h, hb]

theorem normalized_negate_subtract (left right : Bits)
    (hborrow : (subtractBits false left right).2 = true) :
    normalize (negateBits true (subtractBits false left right).1).1 =
      encodeNat (value right - value left) := by
  have hs := subtractBits_identity false left right
  have hn := negateBits_identity true (subtractBits false left right).1
  have hlt := (subtractBits_finalBorrow left right).mp hborrow
  have hr : value right < 2 ^ max left.length right.length :=
    (value_lt_pow_length right).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have hrcast : (value right : ℤ) < (2 : ℤ)^max left.length right.length := by exact_mod_cast hr
  rw [subtractBits_length] at hn
  simp only [hborrow, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
    Nat.cast_one, mul_one, sub_zero] at hs hn
  have hpos : 0 < value (subtractBits false left right).1 := by omega
  have hcarry : (negateBits true (subtractBits false left right).1).2 = false := by
    cases h : (negateBits true (subtractBits false left right).1).2
    · rfl
    · simp only [h, Bool.toNat_true, Nat.cast_one, mul_one] at hn
      omega
  simp only [hcarry, Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero] at hn
  have hv : value (negateBits true (subtractBits false left right).1).1 =
      value right - value left := by omega
  rw [normalize_eq_encodeNat, hv]

def signedWord (sign : Bool) (word : Bits) : Bits :=
  (if word.isEmpty then false else sign) :: word

theorem signedWord_encodeNat (sign : Bool) (n : ℕ) :
    signedWord sign (encodeNat n) = IntMagnitudeMachine.encode (IntMagnitudeMachine.signedValue sign n) := by
  simp [signedWord, IntMagnitudeMachine.encode_signedValue]

def signedAddBits (leftSign rightSign : Bool) (left right : Bits) : Bits :=
  if leftSign = rightSign then signedWord leftSign (normalize (NatAddMachine.addBits false left right))
  else
    let result := subtractBits false left right
    if result.2 then signedWord rightSign (normalize (negateBits true result.1).1)
    else signedWord leftSign (normalize result.1)

theorem signedValue_add_same (sign : Bool) (left right : ℕ) :
    IntMagnitudeMachine.signedValue sign (left + right) =
      IntMagnitudeMachine.signedValue sign left + IntMagnitudeMachine.signedValue sign right := by
  cases sign <;> simp [IntMagnitudeMachine.signedValue]
  ring

theorem signedAddBits_encodeNat (leftSign rightSign : Bool) (left right : ℕ) :
    signedAddBits leftSign rightSign (encodeNat left) (encodeNat right) =
      IntMagnitudeMachine.encode (IntMagnitudeMachine.signedValue leftSign left +
        IntMagnitudeMachine.signedValue rightSign right) := by
  by_cases hsign : leftSign = rightSign
  · subst rightSign
    simp [signedAddBits, NatAddMachine.addBits_encodeNat, signedWord_encodeNat,
      signedValue_add_same, normalize_eq_encodeNat]
  · simp only [signedAddBits, hsign, ↓reduceIte]
    by_cases hborrow : (subtractBits false (encodeNat left) (encodeNat right)).2 = true
    · have hlt : left < right := by simpa using (subtractBits_finalBorrow _ _).mp hborrow
      simp only [hborrow, ↓reduceIte, normalized_negate_subtract _ _ hborrow]
      simp only [value_encodeNat, signedWord_encodeNat]
      congr 1
      cases leftSign <;> cases rightSign <;>
        simp_all [IntMagnitudeMachine.signedValue]
        <;> omega
    · have hfalse : (subtractBits false (encodeNat left) (encodeNat right)).2 = false :=
        Bool.eq_false_iff.mpr hborrow
      have hge : right ≤ left := by
        have := (subtractBits_finalBorrow (encodeNat left) (encodeNat right)).not.mp hborrow
        simpa using this
      have hnormal : normalize (subtractBits false (encodeNat left) (encodeNat right)).1 =
          encodeNat (left - right) := by
        have h := truncatedSubtract_encodeNat left right
        simpa [truncatedSubtract, hfalse] using h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hnormal, signedWord_encodeNat]
      congr 1
      cases leftSign <;> cases rightSign <;>
        simp_all [IntMagnitudeMachine.signedValue]
        <;> omega

theorem signedAddBits_encode (left right : ℤ) :
    signedAddBits (IntMagnitudeMachine.negative left) (IntMagnitudeMachine.negative right)
      (encodeNat left.natAbs) (encodeNat right.natAbs) =
        IntMagnitudeMachine.encode (left + right) := by
  simp [signedAddBits_encodeNat]

end IntAddMachine
end ImpDichotomy.Complexity

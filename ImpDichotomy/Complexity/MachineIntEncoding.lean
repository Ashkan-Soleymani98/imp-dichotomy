import ImpDichotomy.Complexity.MachineNatSubtract
import ImpDichotomy.Complexity.MachineNatMultiply

/-!
# Sign and absolute-magnitude encodings for integer arithmetic

The negative sign is followed by the absolute magnitude, including the
successor in `Int.negSucc n`. This differs explicitly from the predecessor
magnitude used by `PrefixCodec.int`.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace IntMagnitudeMachine

def negative : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def signedValue (sign : Bool) (magnitude : ℕ) : ℤ :=
  if sign then -(magnitude : ℤ) else magnitude

@[simp] theorem signedValue_negative_natAbs (z : ℤ) :
    signedValue (negative z) z.natAbs = z := by
  cases z
  · simp [negative, signedValue]
  · simp only [negative, signedValue, ↓reduceIte, Int.natAbs_negSucc, Int.neg_ofNat_succ]

def encode (z : ℤ) : Bits := negative z :: encodeNat z.natAbs

def decode : Bits → Option ℤ
  | [] => none
  | sign :: magnitude =>
      if canonicalNatBits magnitude then some (signedValue sign (decodeNat magnitude)) else none

@[simp] theorem decode_encode (z : ℤ) : decode (encode z) = some z := by
  simp [decode, encode, canonicalNatBits_encode]

def encoding : FinEncoding ℤ where
  Γ := Bool
  encode := encode
  decode := decode
  decode_encode := decode_encode
  ΓFin := inferInstance

def encodePair (pair : ℤ × ℤ) : List PairSymbol :=
  (encode pair.1).map .bit ++ .separator :: (encode pair.2).map .bit

def decodePair (word : List PairSymbol) : Option (ℤ × ℤ) := do
  let (left, right) ← decodePairSymbols word
  let a ← decode left
  let b ← decode right
  pure (a, b)

@[simp] theorem decodePair_encodePair (pair : ℤ × ℤ) : decodePair (encodePair pair) = some pair := by
  rcases pair with ⟨a, b⟩
  simp [decodePair, encodePair, decodePairSymbols_encode]

def pairEncoding : FinEncoding (ℤ × ℤ) where
  Γ := PairSymbol
  encode := encodePair
  decode := decodePair
  decode_encode := decodePair_encodePair
  ΓFin := inferInstance

@[simp] theorem encodePair_length (pair : ℤ × ℤ) :
    (encodePair pair).length = (encodeNat pair.1.natAbs).length +
      (encodeNat pair.2.natAbs).length + 3 := by
  simp [encodePair, encode]
  omega

theorem encode_signedValue (sign : Bool) (n : ℕ) :
    encode (signedValue sign n) = (if n = 0 then false else sign) :: encodeNat n := by
  cases sign
  · simp [signedValue, encode, negative]
  · cases n with
    | zero => simp [signedValue, encode, negative]
    | succ n => simp only [signedValue, ↓reduceIte, Int.neg_ofNat_succ, encode,
        negative, Int.natAbs_negSucc, Nat.succ_ne_zero, ↓reduceIte]

theorem signedValue_mul (leftSign rightSign : Bool) (left right : ℕ) :
    signedValue (Bool.xor leftSign rightSign) (left * right) =
      signedValue leftSign left * signedValue rightSign right := by
  cases leftSign <;> cases rightSign <;> simp [signedValue]

theorem encode_mul (a b : ℤ) :
    encode (a * b) =
      (if a.natAbs * b.natAbs = 0 then false else Bool.xor (negative a) (negative b)) ::
        encodeNat (a.natAbs * b.natAbs) := by
  have h := signedValue_mul (negative a) (negative b) a.natAbs b.natAbs
  simp only [signedValue_negative_natAbs] at h
  rw [← h, encode_signedValue]

@[simp] theorem encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := congrArg NatSubtractMachine.value h
    simpa [NatSubtractMachine.value] using hv
  · rintro rfl; simp [encodeNat, encodeNum]

def signProduct (left right : Bool) (magnitude : Bits) : Bool :=
  if magnitude.isEmpty then false else Bool.xor left right

theorem signProduct_encodeNat (left right : Bool) (n : ℕ) :
    signProduct left right (encodeNat n) = if n = 0 then false else Bool.xor left right := by
  simp [signProduct]

end IntMagnitudeMachine
end ImpDichotomy.Complexity

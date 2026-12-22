import ImpDichotomy.Complexity.MachineNatAdd

/-!
# Borrow arithmetic on little-endian bit words

The word value below also applies to noncanonical words. Subtraction retains
the finite final borrow separately; trimming the high zero bits gives the
canonical magnitude when that borrow is false.
-/

namespace ImpDichotomy.Complexity

open Computability

namespace NatSubtractMachine

def value : Bits → ℕ
  | [] => 0
  | bit :: rest => bit.toNat + 2 * value rest

@[simp] theorem value_encodePosNum (n : PosNum) : value (encodePosNum n) = (n : ℕ) := by
  induction n <;> simp [encodePosNum, value, *, PosNum.cast_bit0, PosNum.cast_bit1]
  <;> omega

@[simp] theorem value_encodeNat (n : ℕ) : value (encodeNat n) = n := by
  have h (q : Num) : value (encodeNum q) = (q : ℕ) := by
    cases q <;> simp [encodeNum, value]
  exact (h (n : Num)).trans (Num.to_of_nat n)

theorem value_lt_pow_length (word : Bits) : value word < 2 ^ word.length := by
  induction word with
  | nil => simp [value]
  | cons bit rest ih =>
    cases bit <;> simp only [value, Bool.toNat_false, Bool.toNat_true,
      List.length_cons, pow_succ] <;> omega

def normalizedCons (bit : Bool) : Bits → Bits
  | [] => if bit then [true] else []
  | first :: rest => bit :: first :: rest

def normalize : Bits → Bits
  | [] => []
  | bit :: rest => normalizedCons bit (normalize rest)

theorem normalizedCons_encodeNat (bit : Bool) (n : ℕ) :
    normalizedCons bit (encodeNat n) = encodeNat (bit.toNat + 2 * n) := by
  have h (q : Num) : normalizedCons bit (encodeNum q) =
      encodeNum (if bit then Num.bit1 q else Num.bit0 q) := by
    cases q with
    | zero => cases bit <;> rfl
    | pos q => cases q <;> cases bit <;> rfl
  change normalizedCons bit (encodeNum (n : Num)) =
    encodeNum ((bit.toNat + 2 * n : ℕ) : Num)
  rw [h]
  congr 1
  apply Num.to_nat_inj.mp
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.zero_add]
    calc
      ((Num.bit0 (n : Num)) : ℕ) = 2 * ((n : Num) : ℕ) := Num.cast_bit0 _
      _ = 2 * n := by rw [Num.to_of_nat]
      _ = (((2 * n : ℕ) : Num) : ℕ) := (Num.to_of_nat _).symm
  · simp only [↓reduceIte, Bool.toNat_true]
    calc
      ((Num.bit1 (n : Num)) : ℕ) = 2 * ((n : Num) : ℕ) + 1 := Num.cast_bit1 _
      _ = 1 + 2 * n := by rw [Num.to_of_nat]; omega
      _ = (((1 + 2 * n : ℕ) : Num) : ℕ) := (Num.to_of_nat _).symm

theorem normalize_eq_encodeNat (word : Bits) : normalize word = encodeNat (value word) := by
  induction word with
  | nil => simp [normalize, value, encodeNat, encodeNum]
  | cons bit rest ih =>
    simp only [normalize, value, ih, normalizedCons_encodeNat]

def nextBorrow (borrow left right : Bool) : Bool :=
  (!left && right) || (borrow && (!left || right))

def subtractBits : Bool → Bits → Bits → Bits × Bool
  | borrow, [], [] => ([], borrow)
  | borrow, left :: lefts, [] =>
      let result := subtractBits (nextBorrow borrow left false) lefts []
      (NatAddMachine.sumBit borrow left false :: result.1, result.2)
  | borrow, [], right :: rights =>
      let result := subtractBits (nextBorrow borrow false right) [] rights
      (NatAddMachine.sumBit borrow false right :: result.1, result.2)
  | borrow, left :: lefts, right :: rights =>
      let result := subtractBits (nextBorrow borrow left right) lefts rights
      (NatAddMachine.sumBit borrow left right :: result.1, result.2)

theorem subtractBits_length (borrow : Bool) (left right : Bits) :
    (subtractBits borrow left right).1.length = max left.length right.length := by
  induction left generalizing borrow right with
  | nil =>
    induction right generalizing borrow with
    | nil => simp [subtractBits]
    | cons bit right ih => simpa [subtractBits] using congrArg Nat.succ (ih (nextBorrow borrow false bit))
  | cons bit left ih =>
    cases right with
    | nil => simpa [subtractBits] using congrArg Nat.succ (ih (nextBorrow borrow bit false) [])
    | cons bit' right =>
      simpa [subtractBits, Nat.succ_max_succ] using
        congrArg Nat.succ (ih (nextBorrow borrow bit bit') right)

theorem bit_subtract_identity (borrow left right : Bool) :
    (left.toNat : ℤ) - right.toNat - borrow.toNat =
      (NatAddMachine.sumBit borrow left right).toNat - 2 * (nextBorrow borrow left right).toNat := by
  cases borrow <;> cases left <;> cases right <;>
    norm_num [NatAddMachine.sumBit, nextBorrow]

theorem subtractBits_identity (borrow : Bool) (left right : Bits) :
    (value left : ℤ) - value right - borrow.toNat =
      value (subtractBits borrow left right).1 -
        (2 : ℤ) ^ max left.length right.length * (subtractBits borrow left right).2.toNat := by
  induction left generalizing borrow right with
  | nil =>
    induction right generalizing borrow with
    | nil => simp [subtractBits, value]
    | cons bit right ih =>
      have h := ih (nextBorrow borrow false bit)
      have hb := bit_subtract_identity borrow false bit
      simp only [subtractBits, value, List.length_nil, List.length_cons, Nat.zero_max,
        Bool.toNat_false, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, pow_succ] at h hb ⊢
      nlinarith only [h, hb]
  | cons bit left ih =>
    cases right with
    | nil =>
      have h := ih (nextBorrow borrow bit false) []
      have hb := bit_subtract_identity borrow bit false
      simp only [subtractBits, value, List.length_nil, List.length_cons, Nat.max_zero,
        Bool.toNat_false, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, pow_succ] at h hb ⊢
      nlinarith only [h, hb]
    | cons bit' right =>
      have h := ih (nextBorrow borrow bit bit') right
      have hb := bit_subtract_identity borrow bit bit'
      simp only [subtractBits, value, List.length_cons, Nat.succ_max_succ,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ] at h hb ⊢
      nlinarith only [h, hb]

theorem subtractBits_finalBorrow (left right : Bits) :
    (subtractBits false left right).2 = true ↔ value left < value right := by
  have h := subtractBits_identity false left right
  have hb := value_lt_pow_length (subtractBits false left right).1
  rw [subtractBits_length] at hb
  have hcast : (value (subtractBits false left right).1 : ℤ) <
      (2 : ℤ) ^ max left.length right.length := by exact_mod_cast hb
  norm_num at hcast
  cases he : (subtractBits false left right).2 <;>
    simp only [he, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, sub_zero, Bool.false_eq_true] at h ⊢ <;>
    norm_num at h hcast ⊢ <;> omega

def truncatedSubtract (left right : Bits) : Bits :=
  let result := subtractBits false left right
  if result.2 then [] else normalize result.1

theorem truncatedSubtract_value (left right : Bits) :
    truncatedSubtract left right = encodeNat (value left - value right) := by
  have h := subtractBits_identity false left right
  by_cases he : (subtractBits false left right).2 = true
  · have hlt := (subtractBits_finalBorrow left right).mp he
    simp [truncatedSubtract, he, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), encodeNat, encodeNum]
  · have hf : (subtractBits false left right).2 = false := Bool.eq_false_iff.mpr he
    simp only [hf, Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero] at h
    have hv : value (subtractBits false left right).1 = value left - value right := by omega
    simp [truncatedSubtract, hf, normalize_eq_encodeNat, hv]

theorem truncatedSubtract_encodeNat (left right : ℕ) :
    truncatedSubtract (encodeNat left) (encodeNat right) = encodeNat (left - right) := by
  simp [truncatedSubtract_value]

def trimReverse : Bits → Bits
  | [] => []
  | false :: rest => trimReverse rest
  | true :: rest => rest.reverse ++ [true]

theorem trimReverse_eq_normalize (word : Bits) : trimReverse word = normalize word.reverse := by
  have hcons (word : Bits) (bit : Bool) :
      normalize (word ++ [bit]) =
        if bit then word ++ [true] else normalize word := by
    induction word with
    | nil => cases bit <;> rfl
    | cons first word ih =>
      cases bit
      · simp only [List.cons_append, normalize, ih, Bool.false_eq_true, ↓reduceIte]
      · simp only [List.cons_append, normalize, ih, ↓reduceIte]
        cases word <;> rfl
  induction word with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp [trimReverse, List.reverse_cons, hcons, ih]

end NatSubtractMachine
end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.BinaryFractionNormalization

/-! # Canonical signed rational field operations and bit-size bounds

The reciprocal is total at zero. A safe raw denominator adds one precisely
when the numerator is zero, so it is always positive. The zero numerator is
retained by an explicit guard before normalization.
-/

namespace ImpDichotomy.Complexity.NormalizedFractionMachine

def rawNeg (c : RationalCoefficient) : RationalCoefficient := ⟨-c.numerator, c.denominator, c.denominator_pos⟩
def neg (c : RationalCoefficient) : RationalCoefficient := normalize (rawNeg c)

@[simp] theorem value_rawNeg (c : RationalCoefficient) : (rawNeg c).value = -c.value := by
  simp [rawNeg, RationalCoefficient.value, neg_div]

@[simp] theorem value_neg (c : RationalCoefficient) : (neg c).value = -c.value := by
  simp only [neg, value_normalize, value_rawNeg]

theorem neg_eq_ofRat (c : RationalCoefficient) : neg c = RationalCoefficient.ofRat (-c.value) := by
  simp only [neg, normalize, value_rawNeg]

def inverseNumerator (c : RationalCoefficient) : ℤ :=
  if c.numerator = 0 then 0 else
    if IntMagnitudeMachine.negative c.numerator then -(c.denominator : ℤ) else (c.denominator : ℤ)

def inverseDenominator (c : RationalCoefficient) : ℕ :=
  c.numerator.natAbs + if c.numerator = 0 then 1 else 0

theorem inverseDenominator_pos (c : RationalCoefficient) : 0 < inverseDenominator c := by
  by_cases hz : c.numerator = 0
  · simp [inverseDenominator, hz]
  · simpa only [inverseDenominator, hz, if_false, Nat.add_zero] using Int.natAbs_pos.mpr hz

def rawInverse (c : RationalCoefficient) : RationalCoefficient :=
  ⟨inverseNumerator c, inverseDenominator c, inverseDenominator_pos c⟩

def inv (c : RationalCoefficient) : RationalCoefficient := normalize (rawInverse c)

@[simp] theorem value_rawInverse (c : RationalCoefficient) : (rawInverse c).value = c.value⁻¹ := by
  rcases c with ⟨z, d, hd⟩
  cases z with
  | ofNat n =>
    by_cases hn : n = 0
    · subst n
      simp [rawInverse, inverseNumerator, inverseDenominator, RationalCoefficient.value]
    · simp [rawInverse, inverseNumerator, inverseDenominator, IntMagnitudeMachine.negative,
        RationalCoefficient.value, hn, inv_div]
  | negSucc n =>
    simp [rawInverse, inverseNumerator, inverseDenominator, IntMagnitudeMachine.negative,
      RationalCoefficient.value, inv_div, neg_div]
    rw [show (-1 + -(n : ℚ)) = -((n : ℚ) + 1) by ring, div_neg]

@[simp] theorem value_inv (c : RationalCoefficient) : (inv c).value = c.value⁻¹ := by
  simp only [inv, value_normalize, value_rawInverse]

theorem inv_eq_ofRat (c : RationalCoefficient) : inv c = RationalCoefficient.ofRat c.value⁻¹ := by
  simp only [inv, normalize, value_rawInverse]

def sub (pair : RationalCoefficient × RationalCoefficient) : RationalCoefficient := add (pair.1, neg pair.2)
def div (pair : RationalCoefficient × RationalCoefficient) : RationalCoefficient := mul (pair.1, inv pair.2)

@[simp] theorem value_sub (a b : RationalCoefficient) : (sub (a, b)).value = a.value - b.value := by
  simp only [sub, value_add, value_neg, sub_eq_add_neg]

@[simp] theorem value_div (a b : RationalCoefficient) : (div (a, b)).value = a.value / b.value := by
  simp only [div, value_mul, value_inv, div_eq_mul_inv]

theorem sub_eq_ofRat (a b : RationalCoefficient) : sub (a, b) = RationalCoefficient.ofRat (a.value - b.value) := by
  simp only [sub, add, normalize, RationalCoefficient.value_rawAdd, value_neg, sub_eq_add_neg]

theorem div_eq_ofRat (a b : RationalCoefficient) : div (a, b) = RationalCoefficient.ofRat (a.value / b.value) := by
  simp only [div, mul, normalize, RationalCoefficient.value_rawMul, value_inv, div_eq_mul_inv]

theorem rawNeg_length (c : RationalCoefficient) :
    (RawFractionMachine.encode (rawNeg c)).length = (RawFractionMachine.encode c).length := by
  simp only [RawFractionMachine.encode_length, rawNeg, Int.natAbs_neg]

theorem neg_length (c : RationalCoefficient) :
    (RawFractionMachine.encode (neg c)).length ≤ (RawFractionMachine.encode c).length := by
  exact (length_le (rawNeg c)).trans (le_of_eq (rawNeg_length c))

theorem rawInverse_length (c : RationalCoefficient) :
    (RawFractionMachine.encode (rawInverse c)).length ≤ (RawFractionMachine.encode c).length := by
  rw [RawFractionMachine.encode_length, RawFractionMachine.encode_length]
  by_cases hz : c.numerator = 0
  · have hd := Nat.size_pos.mpr c.denominator_pos
    simp only [rawInverse, inverseNumerator, inverseDenominator, hz, if_true, Int.natAbs_zero,
      Nat.size_zero, Nat.zero_add, Nat.size_one]
    omega
  · have hn : (rawInverse c).numerator.natAbs = c.denominator := by
      simp only [rawInverse, inverseNumerator, hz, if_false]
      cases IntMagnitudeMachine.negative c.numerator <;> simp
    have hd : (rawInverse c).denominator = c.numerator.natAbs := by
      simp only [rawInverse, inverseDenominator, hz, if_false, Nat.add_zero]
    rw [hn, hd]
    omega

theorem inv_length (c : RationalCoefficient) :
    (RawFractionMachine.encode (inv c)).length ≤ (RawFractionMachine.encode c).length :=
  (length_le (rawInverse c)).trans (rawInverse_length c)

theorem sub_length (a b : RationalCoefficient) : (RawFractionMachine.encode (sub (a, b))).length ≤
    2 * ((RawFractionMachine.encode a).length + (RawFractionMachine.encode b).length) + 6 := by
  have h := add_length a (neg b)
  have hb := neg_length b
  change (RawFractionMachine.encode (add (a, neg b))).length ≤ _
  omega

theorem div_length (a b : RationalCoefficient) : (RawFractionMachine.encode (div (a, b))).length ≤
    2 * ((RawFractionMachine.encode a).length + (RawFractionMachine.encode b).length) + 4 := by
  have h := mul_length a (inv b)
  have hb := inv_length b
  change (RawFractionMachine.encode (mul (a, inv b))).length ≤ _
  omega

end ImpDichotomy.Complexity.NormalizedFractionMachine

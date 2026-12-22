import ImpDichotomy.Complexity.MachineRawFractionArithmetic
import Mathlib.Data.Rat.Lemmas

/-! # Exact canonical fraction normalization and width bounds

The target is literally the numerator and positive denominator of the
canonical rational value. The algorithms below express its components using
natural gcd/quotients and a signed natural cast, ready for checked machines.
-/

namespace ImpDichotomy.Complexity.NormalizedFractionMachine

def normalize (c : RationalCoefficient) : RationalCoefficient := RationalCoefficient.ofRat c.value
def commonDivisor (c : RationalCoefficient) : ℕ := Nat.gcd c.numerator.natAbs c.denominator
def magnitude (c : RationalCoefficient) : ℕ := c.numerator.natAbs / commonDivisor c
def denominator (c : RationalCoefficient) : ℕ := c.denominator / commonDivisor c
def numerator (c : RationalCoefficient) : ℤ :=
  if IntMagnitudeMachine.negative c.numerator then -(magnitude c : ℤ) else (magnitude c : ℤ)

@[simp] theorem value_normalize (c : RationalCoefficient) : (normalize c).value = c.value :=
  RationalCoefficient.value_ofRat c.value

theorem value_eq_ratNormalize (c : RationalCoefficient) :
    c.value = Rat.normalize c.numerator c.denominator (Nat.ne_of_gt c.denominator_pos) := by
  rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div]
  rfl

theorem normalize_numerator_div (c : RationalCoefficient) :
    (normalize c).numerator = c.numerator / (commonDivisor c : ℤ) := by
  change c.value.num = _
  rw [value_eq_ratNormalize, Rat.num_normalize]
  rfl

theorem normalize_denominator (c : RationalCoefficient) : (normalize c).denominator = denominator c := by
  change c.value.den = _
  rw [value_eq_ratNormalize, Rat.den_normalize]
  rfl

theorem signed_div_of_dvd (z : ℤ) (g : ℕ) (hdivides : g ∣ z.natAbs) :
    (if IntMagnitudeMachine.negative z then -((z.natAbs / g : ℕ) : ℤ)
      else ((z.natAbs / g : ℕ) : ℤ)) = z / (g : ℤ) := by
  cases z with
  | ofNat n => simp [IntMagnitudeMachine.negative, Int.natCast_ediv]
  | negSucc n =>
    change -(( (n + 1) / g : ℕ) : ℤ) = -(((n + 1 : ℕ) : ℤ)) / (g : ℤ)
    have hdiv : (g : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := Int.ofNat_dvd_left.mpr hdivides
    rw [Int.neg_ediv_of_dvd hdiv, ← Int.natCast_ediv]

theorem normalize_numerator (c : RationalCoefficient) : (normalize c).numerator = numerator c := by
  rw [normalize_numerator_div]
  exact (signed_div_of_dvd c.numerator (commonDivisor c) (Nat.gcd_dvd_left _ _)).symm

theorem commonDivisor_pos (c : RationalCoefficient) : 0 < commonDivisor c :=
  Nat.gcd_pos_of_pos_right c.numerator.natAbs c.denominator_pos

theorem denominator_pos (c : RationalCoefficient) : 0 < denominator c :=
  Nat.div_gcd_pos_of_pos_right c.numerator.natAbs c.denominator_pos

theorem numerator_abs_le (c : RationalCoefficient) : (normalize c).numerator.natAbs ≤ c.numerator.natAbs := by
  rw [normalize_numerator_div]
  exact Int.natAbs_ediv_le_natAbs _ _

theorem denominator_le (c : RationalCoefficient) : (normalize c).denominator ≤ c.denominator := by
  rw [normalize_denominator]
  exact Nat.div_le_self _ _

theorem length_le (c : RationalCoefficient) :
    (RawFractionMachine.encode (normalize c)).length ≤ (RawFractionMachine.encode c).length := by
  rw [RawFractionMachine.encode_length, RawFractionMachine.encode_length]
  have hn := Nat.size_le_size (numerator_abs_le c)
  have hd := Nat.size_le_size (denominator_le c)
  omega

theorem reduced (c : RationalCoefficient) : Nat.Coprime (normalize c).numerator.natAbs (normalize c).denominator :=
  c.value.reduced

@[simp] theorem normalize_idempotent (c : RationalCoefficient) : normalize (normalize c) = normalize c := by
  simp only [normalize, RationalCoefficient.value_ofRat]

theorem normalize_eq_iff (a b : RationalCoefficient) : normalize a = normalize b ↔ a.value = b.value := by
  constructor
  · intro h
    have hv := congrArg RationalCoefficient.value h
    simpa only [value_normalize] using hv
  · exact congrArg RationalCoefficient.ofRat

def add (pair : RationalCoefficient × RationalCoefficient) : RationalCoefficient := normalize (pair.1.rawAdd pair.2)
def mul (pair : RationalCoefficient × RationalCoefficient) : RationalCoefficient := normalize (pair.1.rawMul pair.2)

@[simp] theorem value_add (a b : RationalCoefficient) : (add (a, b)).value = a.value + b.value := by
  simp only [add, value_normalize, RationalCoefficient.value_rawAdd]

@[simp] theorem value_mul (a b : RationalCoefficient) : (mul (a, b)).value = a.value * b.value := by
  simp only [mul, value_normalize, RationalCoefficient.value_rawMul]

theorem add_length (a b : RationalCoefficient) : (RawFractionMachine.encode (add (a, b))).length ≤
    2 * ((RawFractionMachine.encode a).length + (RawFractionMachine.encode b).length) + 6 :=
  (length_le (a.rawAdd b)).trans (RawFractionMachine.rawAdd_length a b)

theorem mul_length (a b : RationalCoefficient) : (RawFractionMachine.encode (mul (a, b))).length ≤
    2 * ((RawFractionMachine.encode a).length + (RawFractionMachine.encode b).length) + 4 :=
  (length_le (a.rawMul b)).trans (RawFractionMachine.rawMul_length a b)

end ImpDichotomy.Complexity.NormalizedFractionMachine

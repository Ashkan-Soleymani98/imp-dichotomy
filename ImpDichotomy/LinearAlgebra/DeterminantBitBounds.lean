import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Rat.Lemmas
import ImpDichotomy.Complexity.MachineRawFractionArithmetic

/-! # Canonical bit bounds for integer determinants and their ratios

Leibniz's determinant bound gives a polynomial exponent in matrix order and
entry bit width. Normalizing an integer ratio can only decrease numerator
and denominator magnitudes. These are bounds on canonical rational entries,
not on unreduced products of fractions.
-/

namespace ImpDichotomy.LinearAlgebra

open Complexity

theorem integer_det_natAbs_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (bound : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ bound) : A.det.natAbs ≤ r.factorial * bound ^ r := by
  have hx : ∀ i j, |A i j| ≤ (bound : ℤ) := by
    intro i j
    have hh := h i j
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  have hd := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) hx
  have hd' : |A.det| ≤ (r.factorial : ℤ) * (bound : ℤ) ^ r := by
    simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using hd
  rw [← Int.natCast_natAbs] at hd'
  exact_mod_cast hd'

theorem factorial_le_two_pow_square (r : ℕ) : r.factorial ≤ 2 ^ (r * r) := by
  calc
    r.factorial ≤ r ^ r := Nat.factorial_le_pow r
    _ ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) r
    _ = 2 ^ (r * r) := (pow_mul _ _ _).symm

theorem integer_det_pow_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (width : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ 2 ^ width) :
    A.det.natAbs ≤ 2 ^ (r * r + width * r) := by
  calc
    A.det.natAbs ≤ r.factorial * (2 ^ width) ^ r := integer_det_natAbs_le A _ h
    _ ≤ 2 ^ (r * r) * (2 ^ width) ^ r := Nat.mul_le_mul_right _ (factorial_le_two_pow_square r)
    _ = 2 ^ (r * r + width * r) := by rw [← pow_mul, ← pow_add]

theorem rational_ratio_num_abs_le (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).num.natAbs ≤ a.natAbs := by
  rw [← Rat.divInt_eq_div, Rat.num_divInt]
  have h := Int.natAbs_ediv_le_natAbs (b.sign * a) (b.gcd a : ℤ)
  simpa only [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb, Nat.one_mul] using h

theorem rational_ratio_den_le (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den ≤ b.natAbs := by
  rw [← Rat.divInt_eq_div, Rat.den_divInt, if_neg hb]
  exact Nat.div_le_self _ _

theorem size_le_width_succ {n width : ℕ} (h : n ≤ 2 ^ width) : n.size ≤ width + 1 := by
  apply Nat.size_le.mpr
  have hpow : 2 ^ width < 2 ^ (width + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self width)
  exact h.trans_lt hpow

theorem rational_ratio_canonical_length (a b : ℤ) (hb : b ≠ 0) (width : ℕ)
    (ha : a.natAbs ≤ 2 ^ width) (hden : b.natAbs ≤ 2 ^ width) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat ((a : ℚ) / (b : ℚ)))).length ≤ 2 * width + 4 := by
  have hn := size_le_width_succ ((rational_ratio_num_abs_le a b hb).trans ha)
  have hd := size_le_width_succ ((rational_ratio_den_le a b hb).trans hden)
  rw [RawFractionMachine.encode_length]
  change ((a : ℚ) / (b : ℚ)).num.natAbs.size + ((a : ℚ) / (b : ℚ)).den.size + 2 ≤ _
  omega

theorem determinant_ratio_canonical_length {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ)
    (hB : B.det ≠ 0) (width : ℕ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ width) (hb : ∀ i j, (B i j).natAbs ≤ 2 ^ width) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat ((A.det : ℚ) / (B.det : ℚ)))).length ≤
      2 * (r * r + width * r) + 4 :=
  rational_ratio_canonical_length A.det B.det hB _ (integer_det_pow_bound A width ha) (integer_det_pow_bound B width hb)

end ImpDichotomy.LinearAlgebra

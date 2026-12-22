import ImpDichotomy.LinearAlgebra.DeterminantBitBounds

/-! # Clearing original matrix denominators with polynomial bit growth

The product of all original entry denominators is positive. Its exponent
bound is linear in the number of matrix entries and input entry width.
Every square minor of the cleared integer matrix therefore has a canonical
determinant-ratio bit bound, including minors of different orders.
-/

namespace ImpDichotomy.LinearAlgebra

open Complexity
open scoped BigOperators

def matrixDenominator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∏ i, ∏ j, (A i j).den

theorem matrixDenominator_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : 0 < matrixDenominator A := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  exact (A i j).pos

theorem entry_denominator_dvd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    (A i j).den ∣ matrixDenominator A := by
  have hrow := Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)
  have houter := Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i)
  exact hrow.trans houter

def clearMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (A i j).num * ((matrixDenominator A / (A i j).den : ℕ) : ℤ)

theorem clearMatrix_cast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    (clearMatrix A i j : ℚ) = (matrixDenominator A : ℚ) * A i j := by
  have hm : (((matrixDenominator A / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ)) = (matrixDenominator A : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (entry_denominator_dvd A i j)
  have hd : ((A i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A i j).den_nz
  have hn : ((A i j).num : ℚ) = A i j * ((A i j).den : ℚ) := (div_eq_iff hd).mp (Rat.num_div_den (A i j))
  change (((A i j).num * ((matrixDenominator A / (A i j).den : ℕ) : ℤ) : ℤ) : ℚ) = _
  push_cast
  rw [hn]
  calc
    A i j * ((A i j).den : ℚ) * ((matrixDenominator A / (A i j).den : ℕ) : ℚ) =
        A i j * (((matrixDenominator A / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ)) := by ring
    _ = A i j * (matrixDenominator A : ℚ) := by rw [hm]
    _ = (matrixDenominator A : ℚ) * A i j := mul_comm _ _

theorem matrixDenominator_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (width : ℕ)
    (hden : ∀ i j, (A i j).den ≤ 2 ^ width) : matrixDenominator A ≤ 2 ^ (width * (m * n)) := by
  have hrow (i : Fin m) : (∏ j, (A i j).den) ≤ 2 ^ (width * n) := by
    have h := Finset.prod_le_pow_card Finset.univ (fun j => (A i j).den) (2 ^ width) (fun j _ => hden i j)
    simpa only [Finset.card_univ, Fintype.card_fin, ← pow_mul] using h
  have h := Finset.prod_le_pow_card Finset.univ (fun i => ∏ j, (A i j).den)
    (2 ^ (width * n)) (fun i _ => hrow i)
  change (∏ i, ∏ j, (A i j).den) ≤ _
  convert h using 1; simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
  congr 1
  ring

theorem clearMatrix_entry_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (width : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ 2 ^ width) (hden : ∀ i j, (A i j).den ≤ 2 ^ width)
    (i : Fin m) (j : Fin n) : (clearMatrix A i j).natAbs ≤ 2 ^ (width * (m * n + 1)) := by
  have hL := matrixDenominator_bound A width hden
  calc
    (clearMatrix A i j).natAbs = (A i j).num.natAbs * (matrixDenominator A / (A i j).den) := by
      simp only [clearMatrix, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ 2 ^ width * matrixDenominator A := Nat.mul_le_mul (hnum i j) (Nat.div_le_self _ _)
    _ ≤ 2 ^ width * 2 ^ (width * (m * n)) := Nat.mul_le_mul_left _ hL
    _ = 2 ^ (width * (m * n + 1)) := by rw [← pow_add]; congr 1; ring

theorem clearMatrix_minor_cast {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) :
    (((clearMatrix A).submatrix rows cols).det : ℚ) =
      (matrixDenominator A : ℚ) ^ r * (A.submatrix rows cols).det := by
  rw [Int.cast_det]
  have hm : ((clearMatrix A).submatrix rows cols).map (fun x : ℤ => (x : ℚ)) =
      (matrixDenominator A : ℚ) • A.submatrix rows cols := by
    ext i j
    exact clearMatrix_cast A (rows i) (cols j)
  rw [hm, Matrix.det_smul, Fintype.card_fin]

/-- A denominator-cleared ratio of possibly different-order original minors. -/
theorem original_minor_ratio_cleared {m n r s : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (ar : Fin r → Fin m) (ac : Fin r → Fin n)
    (br : Fin s → Fin m) (bc : Fin s → Fin n) :
    (A.submatrix ar ac).det / (A.submatrix br bc).det =
      ((((clearMatrix A).submatrix ar ac).det * (matrixDenominator A : ℤ) ^ s : ℤ) : ℚ) /
      ((((clearMatrix A).submatrix br bc).det * (matrixDenominator A : ℤ) ^ r : ℤ) : ℚ) := by
  have hL : (matrixDenominator A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (matrixDenominator_pos A).ne'
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [clearMatrix_minor_cast, clearMatrix_minor_cast]
  field_simp

/-- Polynomial bit bound for any ratio of two original rational minors.
The orders may differ, as they do for a cancellation residue's Schur complement.
Repeated row or column selections are allowed. -/
theorem original_minor_ratio_canonical_length {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (width : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ 2 ^ width)
    (hden : ∀ i j, (A i j).den ≤ 2 ^ width)
    (ar : Fin r → Fin m) (ac : Fin r → Fin n)
    (br : Fin s → Fin m) (bc : Fin s → Fin n)
    (hb : (A.submatrix br bc).det ≠ 0) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat
      ((A.submatrix ar ac).det / (A.submatrix br bc).det))).length ≤
      2 * (r*r + s*s + width * (2*m*n+1) * (r+s)) + 4 := by
  let L := matrixDenominator A
  let ZA := ((clearMatrix A).submatrix ar ac).det
  let ZB := ((clearMatrix A).submatrix br bc).det
  have hLpos : 0 < L := matrixDenominator_pos A
  have hL : L ≤ 2 ^ (width * (m*n)) := matrixDenominator_bound A width hden
  have hentry := clearMatrix_entry_bound A width hnum hden
  have ha : ZA.natAbs ≤ 2 ^ (r*r + width*(m*n+1)*r) :=
    integer_det_pow_bound _ _ (fun i j => hentry (ar i) (ac j))
  have hb' : ZB.natAbs ≤ 2 ^ (s*s + width*(m*n+1)*s) :=
    integer_det_pow_bound _ _ (fun i j => hentry (br i) (bc j))
  have hZB : ZB ≠ 0 := by
    intro hz
    have hc := clearMatrix_minor_cast A br bc
    change (ZB : ℚ) = _ at hc
    rw [hz, Int.cast_zero] at hc
    have hLp : (L : ℚ) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hLpos.ne')
    exact hb ((mul_eq_zero.mp hc.symm).resolve_left hLp)
  have hdenne : ZB * (L : ℤ)^r ≠ 0 := mul_ne_zero hZB
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr hLpos.ne'))
  have hexpA : r*r + width*(m*n+1)*r + width*(m*n)*s ≤
      r*r + s*s + width*(2*m*n+1)*(r+s) := by
    calc
      _ ≤ _ + (s*s + width*(m*n)*r + width*(m*n+1)*s) := Nat.le_add_right _ _
      _ = _ := by ring
  have hexpB : s*s + width*(m*n+1)*s + width*(m*n)*r ≤
      r*r + s*s + width*(2*m*n+1)*(r+s) := by
    calc
      _ ≤ _ + (r*r + width*(m*n)*s + width*(m*n+1)*r) := Nat.le_add_right _ _
      _ = _ := by ring
  have hpow (k : ℕ) : L^k ≤ 2^(width*(m*n)*k) := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hL k
  have ha' : (ZA * (L : ℤ)^s).natAbs ≤ 2^(r*r+s*s+width*(2*m*n+1)*(r+s)) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc
      ZA.natAbs * L^s ≤ 2^(r*r+width*(m*n+1)*r) * 2^(width*(m*n)*s) :=
        Nat.mul_le_mul ha (hpow s)
      _ = 2^(r*r+width*(m*n+1)*r+width*(m*n)*s) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hexpA
  have hb'' : (ZB * (L : ℤ)^r).natAbs ≤ 2^(r*r+s*s+width*(2*m*n+1)*(r+s)) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc
      ZB.natAbs * L^r ≤ 2^(s*s+width*(m*n+1)*s) * 2^(width*(m*n)*r) :=
        Nat.mul_le_mul hb' (hpow r)
      _ = 2^(s*s+width*(m*n+1)*s+width*(m*n)*r) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hexpB
  rw [original_minor_ratio_cleared]
  exact rational_ratio_canonical_length _ _ hdenne _ ha' hb''

end ImpDichotomy.LinearAlgebra

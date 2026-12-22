import ImpDichotomy.Complexity.MachineClearEquation

/-! # Shared-denominator bounds for normalized backward substitution

The dot-product numerator is an integer sum of coordinate products. Both the
old pivot value and that dot product share the vector denominator, so one
clearing step multiplies by the basis-row denominator only once.
-/

namespace ImpDichotomy.Complexity.ClearEquationMachine

open Turing Computability
open RationalRowMachine LinearAlgebra
open scoped BigOperators

def replacement (b : RowInsertionMachine.PivotData) (v : RowData) : RationalCoefficient :=
  NormalizedFractionMachine.sub (IndexedPolynomialMachine.lookupValue (b.1,v), MatrixVectorMachine.dot (b.2,v))

theorem clear_eq_update (b : RowInsertionMachine.PivotData) (v : RowData) :
    clear (b,v) = ListUpdateMachine.update (v,(b.1,replacement b v)) := rfl

theorem dataValue_update_inside (v : RowData) (target i : ℕ) (a : RationalCoefficient) (hi : i < v.length) :
    dataValue (ListUpdateMachine.update (v,(target,a))) i =
      if i = target then a.value else dataValue v i := by
  unfold dataValue IndexedPolynomialMachine.lookupValue
  rw [ListUpdateMachine.update_getElem?_inside v target a i hi, Option.getD_some]
  by_cases heq : i = target
  · simp only [heq, ↓reduceIte]
  · simp only [if_neg heq]
    exact congrArg RationalCoefficient.value (IndexedPolynomialMachine.lookupValue_fin v ⟨i,hi⟩).symm

private theorem natAbs_sum_le {α : Type} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

def dotNumerator (basisLength : ℕ) (Z N : ℕ → ℤ) : ℤ := ∑ i : Fin basisLength, Z i.val * N i.val

theorem dotNumerator_bound (basisLength E W N : ℕ) (Z V : ℕ → ℤ)
    (hZ : ∀ i, (Z i).natAbs ≤ 2^W) (hV : ∀ i, (V i).natAbs ≤ 2^E) (hlen : basisLength ≤ N) :
    (dotNumerator basisLength Z V).natAbs ≤ 2^(E+W+N) := by
  calc
    (dotNumerator basisLength Z V).natAbs ≤ ∑ i : Fin basisLength, (Z i.val * V i.val).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin basisLength, 2^(E+W) := Finset.sum_le_sum (fun i _ => by
      rw [Int.natAbs_mul, pow_add]
      simpa only [Nat.mul_comm] using Nat.mul_le_mul (hZ i.val) (hV i.val))
    _ = basisLength * 2^(E+W) := by simp
    _ ≤ 2^N * 2^(E+W) := Nat.mul_le_mul_right _ (hlen.trans Nat.lt_two_pow_self.le)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem dot_value_common (basis v : RowData) (D M : ℕ) (V Z : ℕ → ℤ)
    (hD : 0 < D) (hM : 0 < M)
    (hv : ∀ i, dataValue v i = (V i : ℚ)/(D : ℚ))
    (hb : ∀ i, dataValue basis i = (Z i : ℚ)/(M : ℚ)) :
    (MatrixVectorMachine.dot (basis,v)).value =
      (dotNumerator basis.length Z V : ℚ)/((D*M : ℕ) : ℚ) := by
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [MatrixVectorMachine.dot_eq_ofRat, RationalCoefficient.value_ofRat]
  change (∑ i : Fin basis.length, (basis.get i).value * dataValue v i.val) = _
  have hget (i : Fin basis.length) : (basis.get i).value = dataValue basis i.val :=
    (dataValue_inside basis i.val i.isLt).symm
  simp_rw [hget]
  simp only [dotNumerator, Int.cast_sum, Int.cast_mul, Nat.cast_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv, hb]
  field_simp

theorem replacement_eq_common (b : RowInsertionMachine.PivotData) (v : RowData)
    (D M : ℕ) (V Z : ℕ → ℤ) (hD : 0 < D) (hM : 0 < M)
    (hv : ∀ i, dataValue v i = (V i : ℚ)/(D : ℚ))
    (hb : ∀ i, dataValue b.2 i = (Z i : ℚ)/(M : ℚ)) :
    replacement b v = RationalCoefficient.ofRat
      (((V b.1*(M:ℤ) - dotNumerator b.2.length Z V : ℤ) : ℚ)/((D*M:ℕ):ℚ)) := by
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [replacement, NormalizedFractionMachine.sub_eq_ofRat, dot_value_common b.2 v D M V Z hD hM hv hb]
  change RationalCoefficient.ofRat (dataValue v b.1 - _) = _
  rw [hv]
  apply congrArg RationalCoefficient.ofRat
  push_cast
  field_simp

theorem clear_common_bound_and_replacement_length {E W N : ℕ}
    (b : RowInsertionMachine.PivotData) (v : RowData)
    (hv : HasCommonDataBound v E) (hb : HasCommonDataBound b.2 W) (hlen : b.2.length ≤ N) :
    HasCommonDataBound (clear (b,v)) (E+W+N+1) ∧
      (RawFractionMachine.encode (replacement b v)).length ≤ 2*(E+W+N+1)+4 := by
  obtain ⟨D,hDpos,hD,V,hV,hrep⟩ := hv
  obtain ⟨M,hMpos,hM,Z,hZ,hbasis⟩ := hb
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  let T := dotNumerator b.2.length Z V
  let newNum := V b.1*(M:ℤ)-T
  have hT : T.natAbs ≤ 2^(E+W+N) := dotNumerator_bound b.2.length E W N Z V hZ hV hlen
  have hprod (i : ℕ) : (V i*(M:ℤ)).natAbs ≤ 2^(E+W+N) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      (V i).natAbs*M ≤ 2^E*2^W := Nat.mul_le_mul (hV i) hM
      _ = 2^(E+W) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hnew : newNum.natAbs ≤ 2^(E+W+N+1) := by
    calc
      newNum.natAbs ≤ (V b.1*(M:ℤ)).natAbs+T.natAbs := Int.natAbs_sub_le _ _
      _ ≤ 2^(E+W+N)+2^(E+W+N) := Nat.add_le_add (hprod b.1) hT
      _ = _ := by rw [pow_succ]; omega
  have hden : D*M ≤ 2^(E+W+N+1) := by
    calc
      D*M ≤ 2^E*2^W := Nat.mul_le_mul hD hM
      _ = 2^(E+W) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef : replacement b v = RationalCoefficient.ofRat ((newNum:ℚ)/((D*M:ℕ):ℚ)) :=
    replacement_eq_common b v D M V Z hDpos hMpos hrep hbasis
  constructor
  · refine ⟨D*M, Nat.mul_pos hDpos hMpos, hden,
      fun i => if i < v.length then (if i = b.1 then newNum else V i*(M:ℤ)) else 0, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · split
        · exact hnew
        · exact (hprod i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      · exact Nat.zero_le _
    · intro i
      dsimp only
      by_cases hi : i < v.length
      · rw [if_pos hi, clear_eq_update, dataValue_update_inside v b.1 i (replacement b v) hi]
        by_cases hip : i = b.1
        · rw [if_pos hip, if_pos hip, hcoef, RationalCoefficient.value_ofRat]
        · rw [if_neg hip, if_neg hip, hrep i]
          push_cast
          field_simp
      · rw [if_neg hi, Int.cast_zero, zero_div]
        exact dataValue_outside _ i (by rw [clear_length]; exact Nat.not_lt.mp hi)
  · rw [hcoef]
    have hnonzero : ((D*M:ℕ):ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.mul_pos hDpos hMpos).ne'
    simpa only [Int.cast_natCast] using rational_ratio_canonical_length newNum ((D*M:ℕ):ℤ) hnonzero _ hnew
      (by simpa only [Int.natAbs_natCast] using hden)

end ImpDichotomy.Complexity.ClearEquationMachine

import ImpDichotomy.Algebra.CyclicLifting

/-!
# Prime cyclic rotations

The prime orbit-counting argument in Barto--Kozik Claim 4.8 and the collision
argument in Claim 4.10. No Taylor or absorption result is assumed here.
-/

namespace ImpDichotomy.PrimeRotations

open CyclicCriterion

variable {D : Type} {p : ℕ}

def rotationPerm {R : Set (ZMod p → D)} (hshift : TranslationInvariant R)
    (s : ZMod p) : Equiv.Perm R where
  toFun a := ⟨rotate s a.val, hshift a.val a.property s⟩
  invFun a := ⟨rotate (-s) a.val, hshift a.val a.property (-s)⟩
  left_inv a := by
    apply Subtype.ext
    exact (rotate_rotate (-s) s a.val).trans (by simp)
  right_inv a := by
    apply Subtype.ext
    exact (rotate_rotate s (-s) a.val).trans (by simp)

@[simp]
theorem rotationPerm_val {R : Set (ZMod p → D)} (hshift : TranslationInvariant R)
    (s : ZMod p) (a : R) : (rotationPerm hshift s a).val = rotate s a.val := rfl

theorem rotationPerm_one_pow_val {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (n : ℕ) (a : R) :
    ((rotationPerm hshift 1 ^ n) a).val = rotate (n : ZMod p) a.val := by
  induction n generalizing a with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, rotate_zero]
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, rotationPerm_val, rotate_rotate]
    simp only [Nat.cast_add, Nat.cast_one]

theorem constant_of_rotate_one [NeZero p] (a : ZMod p → D) (h : rotate 1 a = a) :
    a = fun _ => a 0 := by
  have hnat (n : ℕ) : a (n : ZMod p) = a 0 := by
    induction n with
    | zero => simp only [Nat.cast_zero]
    | succ n ih =>
      have hs := congrFun h (n : ZMod p)
      change a ((n : ZMod p) + 1) = a (n : ZMod p) at hs
      simpa only [Nat.cast_add, Nat.cast_one] using hs.trans ih
  funext i
  simpa only [ZMod.natCast_zmod_val] using hnat i.val

/-- Prime orbit counting: a translation-invariant finite relation whose size
is not divisible by the prime has a constant tuple. -/
theorem constant_of_prime_not_dvd_card [Fintype D] [NeZero p]
    (hp : p.Prime) (R : Set (ZMod p → D)) (hshift : TranslationInvariant R)
    (hcard : ¬ p ∣ Nat.card R) : ∃ a : D, (fun _ : ZMod p => a) ∈ R := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let σ : Equiv.Perm R := rotationPerm hshift 1
  have hσ : σ ^ p ^ 1 = 1 := by
    rw [pow_one]
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change ((rotationPerm hshift 1 ^ p) a).val = a.val
    rw [rotationPerm_one_pow_val]
    simp only [ZMod.natCast_self, rotate_zero]
  have hcard' : ¬ p ∣ Fintype.card R := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime hcard' hσ
  have hfix : rotate 1 a.val = a.val := congrArg Subtype.val ha
  have hconstant := constant_of_rotate_one a.val hfix
  exact ⟨a.val 0, hconstant ▸ a.property⟩

/-- The cardinal-power situation occurring in Claim 4.8. -/
theorem constant_of_card_eq_pow [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p)
    (R : Set (ZMod p → D)) (hne : R.Nonempty) (hshift : TranslationInvariant R)
    (n : ℕ) (hcard : Nat.card R = Fintype.card D ^ n) :
    ∃ a : D, (fun _ : ZMod p => a) ∈ R := by
  obtain ⟨a, ha⟩ := hne
  letI : Nonempty D := ⟨a 0⟩
  apply constant_of_prime_not_dvd_card hp R hshift
  rw [hcard]
  intro hdiv
  exact Nat.not_dvd_of_pos_of_lt Fintype.card_pos hsize (hp.dvd_of_dvd_pow hdiv)

/-- Claim 4.10's combinatorial step. In a nonconstant prime-length tuple over
a smaller alphabet, every nonzero offset has an equality that splits after
translation by that offset. -/
theorem exists_collision_fork [Fintype D] [NeZero p] (hp : p.Prime)
    (hsize : Fintype.card D < p) (a : ZMod p → D)
    (hnotconstant : ¬ ∃ c : D, a = fun _ => c)
    (n : ZMod p) (hn : n ≠ 0) :
    ∃ i j : ZMod p, a i = a j ∧ a (i + n) ≠ a (j + n) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_contra h
  have hnext (i j : ZMod p) (hij : a i = a j) : a (i + n) = a (j + n) := by
    by_contra hne
    exact h ⟨i, j, hij, hne⟩
  have hnotinj : ¬ Function.Injective a := by
    intro hinj
    have hle := Fintype.card_le_of_injective a hinj
    have hle' : p ≤ Fintype.card D := by simpa only [ZMod.card] using hle
    exact (not_le_of_gt hsize) hle'
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
  have hiter (q : ℕ) : a (i + (q : ZMod p) * n) = a (j + (q : ZMod p) * n) := by
    induction q with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hij
    | succ q ih =>
      have hs := hnext _ _ ih
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hs
  let δ : ZMod p := j - i
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hshift (x : ZMod p) : a (x + δ) = a x := by
    let q : ZMod p := (x - i) / n
    have hq : i + (q.val : ZMod p) * n = x := by
      rw [ZMod.natCast_zmod_val]
      dsimp [q]
      rw [div_mul_cancel₀ _ hn]
      abel
    have hq' : j + (q.val : ZMod p) * n = x + δ := by
      rw [ZMod.natCast_zmod_val]
      dsimp [q, δ]
      rw [div_mul_cancel₀ _ hn]
      abel
    simpa only [hq, hq'] using (hiter q.val).symm
  have hnat (q : ℕ) : a ((q : ZMod p) * δ) = a 0 := by
    induction q with
    | zero => simp only [Nat.cast_zero, zero_mul]
    | succ q ih =>
      have hs := hshift ((q : ZMod p) * δ)
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hs.trans ih
  apply hnotconstant
  refine ⟨a 0, funext fun x => ?_⟩
  let q : ZMod p := x / δ
  have hq : (q.val : ZMod p) * δ = x := by
    rw [ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ x hδ
  simpa only [hq] using hnat q.val

end ImpDichotomy.PrimeRotations

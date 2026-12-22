import ImpDichotomy.Complexity.DivisionFreeVerifier

/-!
# Bit-growth bounds for division-free evaluation

An explicit exponent bounds the unsigned numerator magnitude and positive
denominator. Multiplication adds exponent budgets; addition adds one more bit.
The resulting sparse-evaluation budget is linear in the sum of input
coefficient widths and factor counts. These are bit-growth bounds, not
machine running-time certificates.
-/

namespace ImpDichotomy.Complexity

def RationalCoefficient.Fits (c : RationalCoefficient) (width : ℕ) : Prop :=
  c.numerator.natAbs ≤ 2 ^ width ∧ c.denominator ≤ 2 ^ width

def RationalCoefficient.binaryWidth (c : RationalCoefficient) : ℕ :=
  max c.numerator.natAbs.size c.denominator.size

theorem RationalCoefficient.fits_binaryWidth (c : RationalCoefficient) : c.Fits c.binaryWidth :=
  ⟨(Nat.size_le.mp (le_max_left _ _)).le, (Nat.size_le.mp (le_max_right _ _)).le⟩

theorem RationalCoefficient.Fits.mono {c : RationalCoefficient} {a b : ℕ}
    (h : c.Fits a) (hab : a ≤ b) : c.Fits b := by
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
  exact ⟨h.1.trans hpow, h.2.trans hpow⟩

theorem RationalCoefficient.Fits.binaryWidth_le {c : RationalCoefficient} {w : ℕ}
    (h : c.Fits w) : c.binaryWidth ≤ w + 1 := by
  have hpow : 2 ^ w < 2 ^ (w + 1) := by
    have hp := Nat.two_pow_pos w
    rw [pow_succ]
    omega
  exact max_le (Nat.size_le.mpr (h.1.trans_lt hpow)) (Nat.size_le.mpr (h.2.trans_lt hpow))

theorem RationalCoefficient.fits_rawZero : rawZero.Fits 0 := by
  norm_num [Fits, rawZero]

theorem RationalCoefficient.fits_rawOne : rawOne.Fits 0 := by
  norm_num [Fits, rawOne]

theorem RationalCoefficient.Fits.rawMul {a b : RationalCoefficient} {wa wb : ℕ}
    (ha : a.Fits wa) (hb : b.Fits wb) : (a.rawMul b).Fits (wa + wb) := by
  constructor
  · change (a.numerator * b.numerator).natAbs ≤ _
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul ha.1 hb.1
  · change a.denominator * b.denominator ≤ _
    rw [pow_add]
    exact Nat.mul_le_mul ha.2 hb.2

theorem RationalCoefficient.Fits.rawAdd {a b : RationalCoefficient} {wa wb : ℕ}
    (ha : a.Fits wa) (hb : b.Fits wb) : (a.rawAdd b).Fits (wa + wb + 1) := by
  constructor
  · change (a.numerator * (b.denominator : ℤ) + b.numerator * (a.denominator : ℤ)).natAbs ≤ _
    calc
      _ ≤ (a.numerator * (b.denominator : ℤ)).natAbs +
          (b.numerator * (a.denominator : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.numerator.natAbs * b.denominator + b.numerator.natAbs * a.denominator := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ 2 ^ wa * 2 ^ wb + 2 ^ wb * 2 ^ wa :=
        Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul hb.1 ha.2)
      _ = 2 ^ (wa + wb + 1) := by rw [pow_succ, pow_add]; ring
  · exact (show a.denominator * b.denominator ≤ 2 ^ (wa + wb) by
        rw [pow_add]; exact Nat.mul_le_mul ha.2 hb.2).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem rawMonomialValue_fits {X : Type} (assignment : X → RationalCoefficient)
    (labelWidth : ℕ) (hlabel : ∀ x, (assignment x).Fits labelWidth) (xs : List X) :
    (rawMonomialValue assignment xs).Fits (xs.length * labelWidth) := by
  induction xs with
  | nil => simpa only [rawMonomialValue, List.length_nil, Nat.zero_mul] using
      RationalCoefficient.fits_rawOne
  | cons x rest ih =>
    simpa only [rawMonomialValue, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      using (hlabel x).rawMul ih

def Term.rawBitBudget {X : Type} {d : ℕ} (labelWidth : ℕ) (t : Term X d) : ℕ :=
  t.coefficient.binaryWidth + t.factors.length * labelWidth

theorem Term.rawValue_fits {X : Type} {d : ℕ} (t : Term X d)
    (assignment : X → RationalCoefficient) (labelWidth : ℕ)
    (hlabel : ∀ x, (assignment x).Fits labelWidth) :
    (t.rawValue assignment).Fits (t.rawBitBudget labelWidth) :=
  t.coefficient.fits_binaryWidth.rawMul (rawMonomialValue_fits assignment labelWidth hlabel t.factors)

def rawSumBitBudget {X : Type} {d : ℕ} (labelWidth : ℕ) (terms : List (Term X d)) : ℕ :=
  (terms.map (fun t => t.rawBitBudget labelWidth + 1)).sum

theorem rawTermSum_fits {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (labelWidth : ℕ) (hlabel : ∀ x, (assignment x).Fits labelWidth) (terms : List (Term X d)) :
    (rawTermSum assignment terms).Fits (rawSumBitBudget labelWidth terms) := by
  induction terms with
  | nil => exact RationalCoefficient.fits_rawZero
  | cons t rest ih =>
    simpa only [rawTermSum, rawSumBitBudget, List.map_cons, List.sum_cons, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using (t.rawValue_fits assignment labelWidth hlabel).rawAdd ih

theorem rawSumBitBudget_le {X : Type} {d : ℕ} (labelWidth coefficientWidth : ℕ)
    (terms : List (Term X d)) (hcoef : ∀ t ∈ terms, t.coefficient.binaryWidth ≤ coefficientWidth) :
    rawSumBitBudget labelWidth terms ≤ terms.length * (coefficientWidth + d * labelWidth + 1) := by
  induction terms with
  | nil => simp [rawSumBitBudget]
  | cons t rest ih =>
    have ht : t.rawBitBudget labelWidth + 1 ≤ coefficientWidth + d * labelWidth + 1 :=
      Nat.add_le_add_right (Nat.add_le_add (hcoef t List.mem_cons_self)
        (Nat.mul_le_mul_right labelWidth t.degree_le)) 1
    have hr := ih (fun s hs => hcoef s (List.mem_cons_of_mem t hs))
    simpa only [rawSumBitBudget, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm] using Nat.add_le_add ht hr

theorem SparsePolynomial.rawValue_binaryWidth_le {X : Type} {d : ℕ}
    (f : SparsePolynomial X d) (assignment : X → RationalCoefficient)
    (labelWidth coefficientWidth : ℕ) (hlabel : ∀ x, (assignment x).Fits labelWidth)
    (hcoef : ∀ t ∈ f.terms, t.coefficient.binaryWidth ≤ coefficientWidth) :
    (f.rawValue assignment).binaryWidth ≤
      f.terms.length * (coefficientWidth + d * labelWidth + 1) + 1 :=
  (rawTermSum_fits assignment labelWidth hlabel f.terms).binaryWidth_le.trans
    (Nat.add_le_add_right (rawSumBitBudget_le labelWidth coefficientWidth f.terms hcoef) 1)

end ImpDichotomy.Complexity

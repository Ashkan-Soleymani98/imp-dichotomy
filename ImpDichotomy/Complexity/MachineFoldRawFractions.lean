import ImpDichotomy.Complexity.MachineFold
import ImpDichotomy.Complexity.MachineRawFractionArithmetic

/-!
# Actual raw-fraction folds with discharged size premises

The sum of the widths of consumed input fractions controls every prefix
accumulator. `Fits` proves this bound independently of execution. The generic
fold compiler then supplies genuine polynomial-time multiplication and sum
loops over binary words.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace RawFractionFoldMachine

def budget (xs : List RationalCoefficient) : ℕ :=
  (xs.map (fun c => c.binaryWidth + 1)).sum

theorem budget_le_code_length (xs : List RationalCoefficient) :
    budget xs ≤ (FoldMachine.encodeList RawFractionMachine.encoding xs).length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have hc := RawFractionMachine.binaryWidth_le_length c
    simp only [budget, List.map_cons, List.sum_cons, FoldMachine.encodeList_cons,
      List.length_append, List.length_map, List.length_cons] at ih ⊢
    change c.binaryWidth + 1 + (xs.map (fun c => c.binaryWidth + 1)).sum ≤
      (RawFractionMachine.encode c).length + ((FoldMachine.encodeList RawFractionMachine.encoding xs).length + 1)
    omega

theorem fold_fits (step : RationalCoefficient × RationalCoefficient → RationalCoefficient)
    (hstep : ∀ (a s : RationalCoefficient) (wa ws : ℕ), a.Fits wa → s.Fits ws →
      (step (a, s)).Fits (wa + ws + 1))
    (xs : List RationalCoefficient) (s : RationalCoefficient) (width : ℕ) (hs : s.Fits width) :
    (FoldMachine.fold step xs s).Fits (width + budget xs) := by
  induction xs generalizing s width with
  | nil => simpa only [FoldMachine.fold_nil, budget, List.map_nil, List.sum_nil, Nat.add_zero] using hs
  | cons c xs ih =>
    have hnext := hstep c s c.binaryWidth width c.fits_binaryWidth hs
    have hrest := ih (step (c, s)) (c.binaryWidth + width + 1) hnext
    have hbudget : (c.binaryWidth + width + 1) + budget xs = width + budget (c :: xs) := by
      simp only [budget, List.map_cons, List.sum_cons]
      omega
    simpa only [FoldMachine.fold_cons, hbudget] using hrest

theorem prefixSizeBound (step : RationalCoefficient × RationalCoefficient → RationalCoefficient)
    (hstep : ∀ (a s : RationalCoefficient) (wa ws : ℕ), a.Fits wa → s.Fits ws →
      (step (a, s)).Fits (wa + ws + 1)) :
    FoldMachine.PrefixSizeBound RawFractionMachine.encoding RawFractionMachine.encoding step
      (2 * Polynomial.X + 4) := by
  intro xs s before after hxs
  have hpref := fold_fits step hstep before s s.binaryWidth s.fits_binaryWidth
  have hw := hpref.binaryWidth_le
  have hlen := RawFractionMachine.length_le_binaryWidth (FoldMachine.fold step before s)
  have hstart := RawFractionMachine.binaryWidth_le_length s
  have hbudget := budget_le_code_length before
  have hprefLen : (FoldMachine.encodeList RawFractionMachine.encoding before).length ≤
      (FoldMachine.encodeList RawFractionMachine.encoding xs).length := by
    rw [hxs, FoldMachine.encodeList_append, List.length_append]
    omega
  have hinput : ((FoldMachine.inputEncoding RawFractionMachine.encoding RawFractionMachine.encoding).encode (xs, s)).length =
      (FoldMachine.encodeList RawFractionMachine.encoding xs).length + (RawFractionMachine.encode s).length + 1 :=
    ProductMachine.encoding_length _ _ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  rw [hinput]
  change (RawFractionMachine.encode (FoldMachine.fold step before s)).length ≤
    2 * ((FoldMachine.encodeList RawFractionMachine.encoding xs).length +
      (RawFractionMachine.encode s).length + 1) + 4
  omega

theorem rawAdd_prefixSizeBound :
    FoldMachine.PrefixSizeBound RawFractionMachine.encoding RawFractionMachine.encoding
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2)
      (2 * Polynomial.X + 4) :=
  prefixSizeBound _ (fun _ _ _ _ ha hs => ha.rawAdd hs)

theorem rawMul_prefixSizeBound :
    FoldMachine.PrefixSizeBound RawFractionMachine.encoding RawFractionMachine.encoding
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2)
      (2 * Polynomial.X + 4) :=
  prefixSizeBound _ (fun _ _ _ _ ha hs => (ha.rawMul hs).mono (Nat.le_succ _))

noncomputable def rawAddComputableInPolyTime :
    TM2ComputableInPolyTime
      (FoldMachine.inputEncoding RawFractionMachine.encoding RawFractionMachine.encoding)
      RawFractionMachine.encoding
      (fun pair : List RationalCoefficient × RationalCoefficient =>
        FoldMachine.fold (fun p : RationalCoefficient × RationalCoefficient => p.1.rawAdd p.2) pair.1 pair.2) :=
  foldComputableInPolyTime _ _ _ RawFractionMachine.rawAddComputableInPolyTime
    (2 * Polynomial.X + 4) rawAdd_prefixSizeBound

noncomputable def rawMulComputableInPolyTime :
    TM2ComputableInPolyTime
      (FoldMachine.inputEncoding RawFractionMachine.encoding RawFractionMachine.encoding)
      RawFractionMachine.encoding
      (fun pair : List RationalCoefficient × RationalCoefficient =>
        FoldMachine.fold (fun p : RationalCoefficient × RationalCoefficient => p.1.rawMul p.2) pair.1 pair.2) :=
  foldComputableInPolyTime _ _ _ RawFractionMachine.rawMulComputableInPolyTime
    (2 * Polynomial.X + 4) rawMul_prefixSizeBound

theorem polynomialTime_rawAddFold :
    PolynomialTime (FoldMachine.inputEncoding RawFractionMachine.encoding RawFractionMachine.encoding)
      RawFractionMachine.encoding
      (fun pair : List RationalCoefficient × RationalCoefficient =>
        FoldMachine.fold (fun p : RationalCoefficient × RationalCoefficient => p.1.rawAdd p.2) pair.1 pair.2) :=
  ⟨rawAddComputableInPolyTime⟩

theorem polynomialTime_rawMulFold :
    PolynomialTime (FoldMachine.inputEncoding RawFractionMachine.encoding RawFractionMachine.encoding)
      RawFractionMachine.encoding
      (fun pair : List RationalCoefficient × RationalCoefficient =>
        FoldMachine.fold (fun p : RationalCoefficient × RationalCoefficient => p.1.rawMul p.2) pair.1 pair.2) :=
  ⟨rawMulComputableInPolyTime⟩

end RawFractionFoldMachine
end ImpDichotomy.Complexity

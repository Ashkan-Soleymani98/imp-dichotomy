import ImpDichotomy.Complexity.MachinePrefixIntEncoder
import ImpDichotomy.Complexity.MachineFold

/-! # Binary long division and its unconditional bit-growth invariant

The divisor, quotient and remainder are mathematical stack values. Every
step shifts each accumulator once and subtracts the fixed divisor at most
once. Width grows by at most one bit even from an arbitrary initial state;
this is the data-size invariant used by the actual fold compiler.
-/

namespace ImpDichotomy.Complexity.NatDivisionMachine

open Computability

abbrev State := ℕ × ℕ × ℕ

def bitValue (bit : Bool) : ℕ := if bit then 1 else 0
@[simp] theorem bitValue_true : bitValue true = 1 := rfl
@[simp] theorem bitValue_false : bitValue false = 0 := rfl
def horner (n : ℕ) (bit : Bool) : ℕ := 2 * n + bitValue bit
def read (bits : Bits) : ℕ := bits.foldl horner 0

theorem read_snoc (bits : Bits) (bit : Bool) : read (bits ++ [bit]) = horner (read bits) bit := by
  simp [read, List.foldl_append]

@[simp] theorem read_encodePosNum (n : PosNum) : read (encodePosNum n).reverse = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    simp only [encodePosNum, List.reverse_cons, read_snoc, ih, horner, bitValue,
      Bool.false_eq_true, if_false, Nat.add_zero, PosNum.cast_bit0]
    omega
  | bit1 n ih =>
    simp only [encodePosNum, List.reverse_cons, read_snoc, ih, horner, bitValue,
      if_true, PosNum.cast_bit1]
    omega

@[simp] theorem read_encodeNat (n : ℕ) : read (encodeNat n).reverse = n := by
  have h (q : Num) : read (encodeNum q).reverse = (q : ℕ) := by
    cases q with
    | zero => rfl
    | pos p => exact read_encodePosNum p
  exact (h (n : Num)).trans (Num.to_of_nat n)

def nextR (bit : Bool) (state : State) : ℕ := horner state.2.2 bit
def take (bit : Bool) (state : State) : Bool :=
  decide (0 < state.1) && !decide (nextR bit state < state.1)

def step (pair : Bool × State) : State :=
  let bit := pair.1
  let state := pair.2
  let flag := take bit state
  (state.1, (horner state.2.1 flag, nextR bit state - (if flag then state.1 else 0)))

@[simp] theorem step_divisor (bit : Bool) (state : State) : (step (bit, state)).1 = state.1 := rfl

theorem bitValue_le (bit : Bool) : bitValue bit ≤ 1 := by cases bit <;> decide

theorem horner_size (n : ℕ) (bit : Bool) : (horner n bit).size ≤ n.size + 1 := by
  apply Nat.size_le.mpr
  have hn := Nat.lt_size_self n
  have hb := bitValue_le bit
  rw [pow_succ]
  dsimp [horner]
  omega

theorem step_quotient_size (bit : Bool) (state : State) :
    (step (bit, state)).2.1.size ≤ state.2.1.size + 1 := horner_size _ _

theorem step_remainder_size (bit : Bool) (state : State) :
    (step (bit, state)).2.2.size ≤ state.2.2.size + 1 := by
  exact (Nat.size_le_size (Nat.sub_le _ _)).trans (horner_size _ _)

def stateEncoding : FinEncoding State :=
  ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)

@[simp] theorem stateEncoding_length (state : State) :
    (stateEncoding.encode state).length = state.1.size + state.2.1.size + state.2.2.size + 2 := by
  simp only [stateEncoding, ProductMachine.encoding_length]
  change (encodeNat state.1).length + ((encodeNat state.2.1).length + (encodeNat state.2.2).length + 1) + 1 = _
  simp only [PrefixCodec.encodeNat_length]
  omega

theorem step_length (bit : Bool) (state : State) :
    (stateEncoding.encode (step (bit, state))).length ≤ (stateEncoding.encode state).length + 2 := by
  rw [stateEncoding_length, stateEncoding_length, step_divisor]
  have hq := step_quotient_size bit state
  have hr := step_remainder_size bit state
  omega

theorem fold_length (bits : Bits) (state : State) :
    (stateEncoding.encode (FoldMachine.fold step bits state)).length ≤
      (stateEncoding.encode state).length + 2 * bits.length := by
  induction bits generalizing state with
  | nil => simp only [FoldMachine.fold_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl]
  | cons bit bits ih =>
    have ht := ih (step (bit, state))
    have hs := step_length bit state
    simp only [FoldMachine.fold_cons, List.length_cons]
    omega

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound finEncodingBoolBool stateEncoding step (3 * Polynomial.X) := by
  intro bits state before after hdecomp
  have hcount := FoldMachine.length_le_encodeList_length finEncodingBoolBool before
  have hprefix : (FoldMachine.encodeList finEncodingBoolBool before).length ≤
      (FoldMachine.encodeList finEncodingBoolBool bits).length := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append]
    omega
  have hbound := fold_length before state
  rw [FoldMachine.inputEncoding, ProductMachine.encoding_length]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  change (stateEncoding.encode (FoldMachine.fold step before state)).length ≤
    3 * ((FoldMachine.encodeList finEncodingBoolBool bits).length + (stateEncoding.encode state).length + 1)
  omega

def Invariant (divisor value : ℕ) (state : State) : Prop :=
  state.1 = divisor ∧ state.2.2 + divisor * state.2.1 = value ∧ state.2.2 < divisor

theorem take_eq_true (bit : Bool) (state : State) :
    take bit state = true ↔ 0 < state.1 ∧ state.1 ≤ nextR bit state := by
  simp only [take, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem invariant_step {divisor value : ℕ} {state : State} (h : Invariant divisor value state) (bit : Bool) :
    Invariant divisor (horner value bit) (step (bit, state)) := by
  obtain ⟨hd, heq, hr⟩ := h
  have hpos : 0 < divisor := by omega
  have hb := bitValue_le bit
  have hnext : nextR bit state < 2 * divisor := by dsimp [nextR, horner]; omega
  by_cases ht : take bit state = true
  · have hge : divisor ≤ nextR bit state := by
      have hf := (take_eq_true bit state).mp ht
      simpa only [hd] using hf.2
    have hsub := Nat.sub_add_cancel hge
    refine ⟨hd, ?_, ?_⟩
    · simp only [step, ht, if_true, horner, bitValue_true]
      simp only [hd] at hsub ⊢
      dsimp [nextR, horner] at hsub ⊢
      nlinarith
    · simpa only [step, ht, if_true, hd] using (show nextR bit state - divisor < divisor by omega)
  · have hf : take bit state = false := Bool.eq_false_iff.mpr ht
    have hlt : nextR bit state < divisor := by
      have hnot := (take_eq_true bit state).not.mp ht
      rw [hd] at hnot
      omega
    refine ⟨hd, ?_, ?_⟩
    · simp only [step, hf, horner, bitValue_false, Nat.add_zero]
      dsimp [nextR, horner]
      nlinarith
    · simpa only [step, hf, if_false, Nat.sub_zero] using hlt

theorem invariant_fold (bits : Bits) {divisor value : ℕ} {state : State}
    (h : Invariant divisor value state) :
    Invariant divisor (bits.foldl horner value) (FoldMachine.fold step bits state) := by
  induction bits generalizing value state with
  | nil => exact h
  | cons bit bits ih => exact ih (invariant_step h bit)

theorem fold_zero (bits : Bits) (value : ℕ) :
    FoldMachine.fold step bits (0, (0, value)) = (0, (0, bits.foldl horner value)) := by
  induction bits generalizing value with
  | nil => rfl
  | cons bit bits ih =>
    change FoldMachine.fold step bits (step (bit, (0, (0, value)))) = _
    have hs : step (bit, (0, (0, value))) = (0, (0, horner value bit)) := by
      simp [step, take, nextR, horner, bitValue]
    rw [hs, ih]
    rfl

theorem fold_divMod (dividend divisor : ℕ) :
    (FoldMachine.fold step (encodeNat dividend).reverse (divisor, (0, 0))).2 =
      (dividend / divisor, dividend % divisor) := by
  by_cases hzero : divisor = 0
  · subst divisor
    rw [fold_zero]
    change (0, read (encodeNat dividend).reverse) = (dividend / 0, dividend % 0)
    simp only [read_encodeNat, Nat.div_zero, Nat.mod_zero]
  · have hpos := Nat.pos_of_ne_zero hzero
    have hinit : Invariant divisor 0 (divisor, (0, 0)) := by exact ⟨rfl, by simp, hpos⟩
    have h := invariant_fold (encodeNat dividend).reverse hinit
    change Invariant divisor (read (encodeNat dividend).reverse) _ at h
    rw [read_encodeNat] at h
    obtain ⟨_, heq, hlt⟩ := h
    have hqr := (Nat.div_mod_unique hpos).mpr ⟨heq, hlt⟩
    exact Prod.ext hqr.1.symm hqr.2.symm

end ImpDichotomy.Complexity.NatDivisionMachine

import ImpDichotomy.Complexity.MachineNatDivision

/-! # A bit-length bounded Euclidean algorithm

Each tick performs two Euclidean steps. Unless already finished, those two
steps either finish or strictly decrease the sum of operand bit lengths.
Consequently the original binary digits supply enough ticks; no numeric
value controls the number of iterations.
-/

namespace ImpDichotomy.Complexity.NatGcdMachine

open Computability

abbrev State := ℕ × ℕ
def stateEncoding : FinEncoding State := NatDivisionMachine.inputEncoding
def potential (state : State) : ℕ := state.1.size + state.2.size

def euclid (state : State) : State := if state.2 = 0 then state else (state.2, state.1 % state.2)
def step (pair : Bool × State) : State := euclid (euclid pair.2)

theorem remainder_double_lt {n d : ℕ} (hpositive : 0 < d) (hle : d ≤ n) : 2 * (n % d) < n := by
  have hr := Nat.mod_lt n hpositive
  by_cases hdouble : 2 * d ≤ n
  · omega
  · rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (show n - d < d by omega)]
    omega

theorem size_lt_of_double_lt {r n : ℕ} (h : 2 * r < n) : r.size < n.size := by
  have hpos : 0 < n.size := Nat.size_pos.mpr (by omega)
  have hpow := Nat.lt_size_self n
  have heq : n.size - 1 + 1 = n.size := by omega
  have hpowEq : 2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
    calc
      2 ^ n.size = 2 ^ (n.size - 1 + 1) := by rw [heq]
      _ = 2 ^ (n.size - 1) * 2 := pow_succ _ _
  rw [hpowEq] at hpow
  have hr : r < 2 ^ (n.size - 1) := by omega
  have hs := Nat.size_le.mpr hr
  omega

theorem euclid_potential_le (state : State) : potential (euclid state) ≤ potential state := by
  by_cases hzero : state.2 = 0
  · simp only [euclid, hzero, if_true, le_refl]
  · have hsize := Nat.size_le_size (Nat.mod_le state.1 state.2)
    simp only [euclid, hzero, if_false, potential]
    omega

theorem euclid_potential_lt (state : State) (hpositive : 0 < state.2) (hle : state.2 ≤ state.1) :
    potential (euclid state) < potential state := by
  have hsize := size_lt_of_double_lt (remainder_double_lt hpositive hle)
  simp only [euclid, Nat.ne_of_gt hpositive, if_false, potential]
  omega

theorem step_progress (bit : Bool) (state : State) (hnonzero : state.2 ≠ 0) :
    (step (bit, state)).2 = 0 ∨ potential (step (bit, state)) < potential state := by
  by_cases hfirst : state.1 = 0
  · left
    simp [step, euclid, hfirst, hnonzero]
  · right
    by_cases horder : state.2 ≤ state.1
    · exact (euclid_potential_le (euclid state)).trans_lt
        (euclid_potential_lt state (Nat.pos_of_ne_zero hnonzero) horder)
    · have hswap : euclid state = (state.2, state.1) := by
        simp [euclid, hnonzero, Nat.mod_eq_of_lt (show state.1 < state.2 by omega)]
      change potential (euclid (euclid state)) < potential state
      rw [hswap]
      have hlt := euclid_potential_lt (state.2, state.1) (Nat.pos_of_ne_zero hfirst)
        (show state.1 ≤ state.2 by omega)
      simpa only [potential, Nat.add_comm] using hlt

theorem gcd_euclid (state : State) : Nat.gcd (euclid state).1 (euclid state).2 = Nat.gcd state.1 state.2 := by
  by_cases hzero : state.2 = 0
  · simp [euclid, hzero]
  · simp only [euclid, hzero, if_false]
    calc
      Nat.gcd state.2 (state.1 % state.2) = Nat.gcd (state.1 % state.2) state.2 := Nat.gcd_comm _ _
      _ = Nat.gcd state.2 state.1 := (Nat.gcd_rec _ _).symm
      _ = Nat.gcd state.1 state.2 := Nat.gcd_comm _ _

theorem gcd_step (bit : Bool) (state : State) :
    Nat.gcd (step (bit, state)).1 (step (bit, state)).2 = Nat.gcd state.1 state.2 := by
  exact (gcd_euclid (euclid state)).trans (gcd_euclid state)

theorem fold_fixed (bits : Bits) (state : State) (hzero : state.2 = 0) :
    FoldMachine.fold step bits state = state := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    have hs : step (bit, state) = state := by simp [step, euclid, hzero]
    simpa only [FoldMachine.fold_cons, hs] using ih

theorem fold_done (bits : Bits) (state : State) (hbound : potential state ≤ bits.length) :
    (FoldMachine.fold step bits state).2 = 0 := by
  induction bits generalizing state with
  | nil =>
    have hs : state.2.size = 0 := by simp only [potential, List.length_nil] at hbound; omega
    exact Nat.size_eq_zero.mp hs
  | cons bit bits ih =>
    by_cases hzero : state.2 = 0
    · rw [fold_fixed _ _ hzero]
      exact hzero
    · cases step_progress bit state hzero with
      | inl hdone =>
        rw [FoldMachine.fold_cons, fold_fixed _ _ hdone]
        exact hdone
      | inr hless =>
        exact ih (step (bit, state)) (by simp only [List.length_cons] at hbound; omega)

theorem gcd_fold (bits : Bits) (state : State) :
    Nat.gcd (FoldMachine.fold step bits state).1 (FoldMachine.fold step bits state).2 = Nat.gcd state.1 state.2 := by
  induction bits generalizing state with
  | nil => rfl
  | cons bit bits ih =>
    rw [FoldMachine.fold_cons, ih, gcd_step]

def ticks (state : State) : Bits := encodeNat state.1 ++ encodeNat state.2

@[simp] theorem ticks_length (state : State) : (ticks state).length = potential state := by
  simp [ticks, potential, PrefixCodec.encodeNat_length]

theorem fold_gcd (state : State) : (FoldMachine.fold step (ticks state) state).1 = Nat.gcd state.1 state.2 := by
  have hdone := fold_done (ticks state) state (by rw [ticks_length])
  simpa only [hdone, Nat.gcd_zero_right] using gcd_fold (ticks state) state

@[simp] theorem stateEncoding_length (state : State) : (stateEncoding.encode state).length = potential state + 1 := by
  rw [stateEncoding, NatDivisionMachine.inputEncoding, ProductMachine.encoding_length]
  change (encodeNat state.1).length + (encodeNat state.2).length + 1 = _
  simp only [potential, PrefixCodec.encodeNat_length]

theorem step_length (bit : Bool) (state : State) :
    (stateEncoding.encode (step (bit, state))).length ≤ (stateEncoding.encode state).length := by
  have hle := (euclid_potential_le (euclid state)).trans (euclid_potential_le state)
  simpa only [stateEncoding_length, step, Nat.add_le_add_iff_right] using Nat.add_le_add_right hle 1

theorem fold_length (bits : Bits) (state : State) :
    (stateEncoding.encode (FoldMachine.fold step bits state)).length ≤ (stateEncoding.encode state).length := by
  induction bits generalizing state with
  | nil => exact le_refl _
  | cons bit bits ih => exact (ih (step (bit, state))).trans (step_length bit state)

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound finEncodingBoolBool stateEncoding step Polynomial.X := by
  intro bits state before after hdecomp
  have h := fold_length before state
  rw [FoldMachine.inputEncoding, ProductMachine.encoding_length]
  simp only [Polynomial.eval_X]
  omega

end ImpDichotomy.Complexity.NatGcdMachine

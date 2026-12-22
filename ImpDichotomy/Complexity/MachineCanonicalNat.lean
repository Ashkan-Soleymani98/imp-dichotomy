import ImpDichotomy.Complexity.MachineIncrement

/-!
# Checking canonical binary naturals with finite control

A little-endian word is canonical precisely when it is empty or ends in one.
The machine consumes the word, retaining only its last bit, and outputs the
test result in at most `input.length + 1` actual TM2 steps.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

def canonicalNatBits (input : Bits) : Bool := input.getLast?.getD true

theorem canonicalNatBits_eq_true_iff (input : Bits) :
    canonicalNatBits input = true ↔ input = [] ∨ input.getLast? = some true := by
  cases input with
  | nil => simp [canonicalNatBits]
  | cons b rest => simp [canonicalNatBits, List.getLast?_cons]

theorem encodePosNum_getLast (n : PosNum) : (encodePosNum n).getLast? = some true := by
  induction n with
  | one => rfl
  | bit0 n ih => simp [encodePosNum, List.getLast?_cons, ih]
  | bit1 n ih => simp [encodePosNum, List.getLast?_cons, ih]

theorem canonicalNatBits_encode (n : ℕ) : canonicalNatBits (encodeNat n) = true := by
  change canonicalNatBits (encodeNum (n : Num)) = true
  cases (n : Num) with
  | zero => rfl
  | pos p => simp [encodeNum, canonicalNatBits, encodePosNum_getLast]

theorem encodePosNum_decode_of_getLast (input : Bits) (h : input.getLast? = some true) :
    encodePosNum (decodePosNum input) = input := by
  induction input with
  | nil => simp at h
  | cons b rest ih =>
    cases rest with
    | nil => cases b <;> simp_all [decodePosNum, encodePosNum]
    | cons c rest =>
      have hrest : (c :: rest).getLast? = some true := by simpa using h
      have ht := ih hrest
      cases b <;> simp [decodePosNum, encodePosNum, ht]

theorem encodeNat_decode_of_canonical (input : Bits) (h : canonicalNatBits input = true) :
    encodeNat (decodeNat input) = input := by
  change encodeNum (((decodeNum input : Num) : ℕ) : Num) = input
  rw [Num.of_to_nat]
  rcases (canonicalNatBits_eq_true_iff input).mp h with he | he
  · subst input; rfl
  · have hne : input ≠ [] := by intro hn; simp [hn] at he
    simpa [decodeNum, hne, encodeNum] using encodePosNum_decode_of_getLast input he

theorem encodeNat_decode_eq_iff_canonical (input : Bits) :
    encodeNat (decodeNat input) = input ↔ canonicalNatBits input = true := by
  constructor
  · intro h
    rw [← h]
    exact canonicalNatBits_encode _
  · exact encodeNat_decode_of_canonical input

namespace CanonicalNatMachine

inductive Stack
  | input
  | output
  deriving DecidableEq, Fintype

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (true, false)
  m _ := .pop .input (fun state head => (head.getD state.1, head.isSome))
    (.branch Prod.snd
      (.load (fun state => (state.1, false)) (.goto (fun _ => ())))
      (.push .output Prod.fst (.load (fun _ => (true, false)) .halt)))

def cfg (last : Bool) (input : Bits) : computer.Cfg where
  l := some ()
  var := (last, false)
  stk
    | .input => input
    | .output => []

theorem init_eq_cfg (input : Bits) : initList computer input = cfg true input := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem cons_step (last b : Bool) (input : Bits) :
    computer.step (cfg last (b :: input)) = some (cfg b input) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem nil_step (last : Bool) : computer.step (cfg last []) = some (haltList computer [last]) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def run (last : Bool) (input : Bits) :
    EvalsToInTime computer.step (cfg last input)
      (some (haltList computer [input.getLast?.getD last])) (input.length + 1) := by
  induction input generalizing last with
  | nil => exact ⟨⟨1, nil_step last⟩, le_refl _⟩
  | cons b input ih =>
    let htail := ih b
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      cons_step, List.getLast?_cons, Option.getD_some] using htail.evals_in_steps

def computer_outputs (input : Bits) :
    TM2OutputsInTime computer input (some [canonicalNatBits input]) (input.length + 1) := by
  change EvalsToInTime computer.step (initList computer input)
    (some (haltList computer [canonicalNatBits input])) (input.length + 1)
  rw [init_eq_cfg]
  exact run true input

end CanonicalNatMachine

noncomputable def canonicalNatBitsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool canonicalNatBits where
  tm := CanonicalNatMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun input := by
    change TM2OutputsInTime CanonicalNatMachine.computer (input.map id)
      (some ((encodeBool (canonicalNatBits input)).map id))
      ((Polynomial.X + 1).eval input.length)
    simpa [encodeBool] using CanonicalNatMachine.computer_outputs input

theorem polynomialTime_canonicalNatBits :
    PolynomialTime bitsEncoding finEncodingBoolBool canonicalNatBits :=
  ⟨canonicalNatBitsComputableInPolyTime⟩

end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.MachineFraming

/-!
# An actual TM2 machine for prefix bit unframing

The output alphabet has separate failure, success, delimiter, and Boolean-bit
symbols. On success the machine preserves both payload and unconsumed suffix.
All input and work stacks are empty on halt. The finite program parses one
tag/value pair at a time and finishes with stack reversals.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace UnframingMachine

inductive Symbol
  | failure
  | success
  | delimiter
  | bit : Bool → Symbol
  deriving DecidableEq, Fintype

def encodeOutput : Option (Bits × Bits) → List Symbol
  | none => [.failure]
  | some (payload, suffix) =>
      .success :: (payload.map .bit ++ .delimiter :: suffix.map .bit)

def decodeBits : List Symbol → Option Bits
  | [] => some []
  | .bit b :: rest => List.cons b <$> decodeBits rest
  | _ => none

def decodePair : List Symbol → Option (Bits × Bits)
  | [] => none
  | .delimiter :: rest => (fun suffix => ([], suffix)) <$> decodeBits rest
  | .bit b :: rest => (fun ps => (b :: ps.1, ps.2)) <$> decodePair rest
  | _ => none

def decodeOutput : List Symbol → Option (Option (Bits × Bits))
  | [.failure] => some none
  | .success :: rest => some <$> decodePair rest
  | _ => none

@[simp]
theorem decodeBits_map (bits : Bits) : decodeBits (bits.map .bit) = some bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [decodeBits, ih]

@[simp]
theorem decodePair_encode (payload suffix : Bits) :
    decodePair (payload.map .bit ++ .delimiter :: suffix.map .bit) =
      some (payload, suffix) := by
  induction payload with
  | nil => simp [decodePair]
  | cons b rest ih => simp [decodePair, ih]

@[simp]
theorem decodeOutput_encodeOutput (result : Option (Bits × Bits)) :
    decodeOutput (encodeOutput result) = some result := by
  cases result with
  | none => rfl
  | some ps => rcases ps with ⟨payload, suffix⟩; simp [encodeOutput, decodeOutput]

def outputEncoding : FinEncoding (Option (Bits × Bits)) where
  Γ := Symbol
  encode := encodeOutput
  decode := decodeOutput
  decode_encode := decodeOutput_encodeOutput
  ΓFin := inferInstance

@[simp]
theorem encodeOutput_length_some (payload suffix : Bits) :
    (encodeOutput (some (payload, suffix))).length = payload.length + suffix.length + 2 := by
  simp [encodeOutput]
  omega

inductive Stack
  | input
  | payload
  | suffix
  | output
  deriving DecidableEq, Fintype

inductive Label
  | tag
  | value
  | collectSuffix
  | flushSuffix
  | flushPayload
  | failure
  deriving DecidableEq, Fintype

def alphabet : Stack → Type
  | .input | .payload | .suffix => Bool
  | .output => Symbol

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet
  Λ := Label
  main := .tag
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | .tag => .pop .input (fun _ head => head)
        (.branch Option.isSome
          (.branch (fun state => state.getD false)
            (.load (fun _ => none) (.goto (fun _ => .value)))
            (.load (fun _ => none) (.goto (fun _ => .collectSuffix))))
          (.load (fun _ => none) (.goto (fun _ => .failure))))
    | .value => .pop .input (fun _ head => head)
        (.branch Option.isSome
          (.push .payload (fun state => state.getD false)
            (.load (fun _ => none) (.goto (fun _ => .tag))))
          (.load (fun _ => none) (.goto (fun _ => .failure))))
    | .collectSuffix => .pop .input (fun _ head => head)
        (.branch Option.isSome
          (.push .suffix (fun state => state.getD false)
            (.load (fun _ => none) (.goto (fun _ => .collectSuffix))))
          (.load (fun _ => none) (.goto (fun _ => .flushSuffix))))
    | .flushSuffix => .pop .suffix (fun _ head => head)
        (.branch Option.isSome
          (.push .output (fun state => .bit (state.getD false))
            (.load (fun _ => none) (.goto (fun _ => .flushSuffix))))
          (.push .output (fun _ => .delimiter)
            (.load (fun _ => none) (.goto (fun _ => .flushPayload)))))
    | .flushPayload => .pop .payload (fun _ head => head)
        (.branch Option.isSome
          (.push .output (fun state => .bit (state.getD false))
            (.load (fun _ => none) (.goto (fun _ => .flushPayload))))
          (.push .output (fun _ => .success) (.load (fun _ => none) .halt)))
    | .failure => .pop .payload (fun _ head => head)
        (.branch Option.isSome
          (.load (fun _ => none) (.goto (fun _ => .failure)))
          (.push .output (fun _ => .failure) (.load (fun _ => none) .halt)))

def cfg (label : Label) (input payload suffix : Bits) (output : List Symbol) : computer.Cfg where
  l := some label
  var := none
  stk
    | .input => input
    | .payload => payload
    | .suffix => suffix
    | .output => output

theorem init_eq_cfg (input : Bits) : initList computer input = cfg .tag input [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem tag_nil_step (payload : Bits) :
    computer.step (cfg .tag [] payload [] []) = some (cfg .failure [] payload [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem tag_false_step (input payload : Bits) :
    computer.step (cfg .tag (false :: input) payload [] []) =
      some (cfg .collectSuffix input payload [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem tag_true_step (input payload : Bits) :
    computer.step (cfg .tag (true :: input) payload [] []) = some (cfg .value input payload [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem value_nil_step (payload : Bits) :
    computer.step (cfg .value [] payload [] []) = some (cfg .failure [] payload [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem value_cons_step (b : Bool) (input payload : Bits) :
    computer.step (cfg .value (b :: input) payload [] []) = some (cfg .tag input (b :: payload) [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem collect_nil_step (payload suffix : Bits) (output : List Symbol) :
    computer.step (cfg .collectSuffix [] payload suffix output) =
      some (cfg .flushSuffix [] payload suffix output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem collect_cons_step (b : Bool) (input payload suffix : Bits) (output : List Symbol) :
    computer.step (cfg .collectSuffix (b :: input) payload suffix output) =
      some (cfg .collectSuffix input payload (b :: suffix) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flushSuffix_nil_step (payload : Bits) (output : List Symbol) :
    computer.step (cfg .flushSuffix [] payload [] output) =
      some (cfg .flushPayload [] payload [] (.delimiter :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flushSuffix_cons_step (b : Bool) (payload suffix : Bits) (output : List Symbol) :
    computer.step (cfg .flushSuffix [] payload (b :: suffix) output) =
      some (cfg .flushSuffix [] payload suffix (.bit b :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flushPayload_nil_step (output : List Symbol) :
    computer.step (cfg .flushPayload [] [] [] output) =
      some (haltList computer (.success :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flushPayload_cons_step (b : Bool) (payload : Bits) (output : List Symbol) :
    computer.step (cfg .flushPayload [] (b :: payload) [] output) =
      some (cfg .flushPayload [] payload [] (.bit b :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem failure_nil_step : computer.step (cfg .failure [] [] [] []) =
    some (haltList computer [.failure]) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem failure_cons_step (b : Bool) (payload : Bits) :
    computer.step (cfg .failure [] (b :: payload) [] []) =
      some (cfg .failure [] payload [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def one_step (a b : computer.Cfg) (h : computer.step a = some b) :
    EvalsToInTime computer.step a (some b) 1 := ⟨⟨1, h⟩, le_refl _⟩

def widen {a : computer.Cfg} {b : Option computer.Cfg} {m n : ℕ}
    (h : EvalsToInTime computer.step a b m) (hmn : m ≤ n) :
    EvalsToInTime computer.step a b n := ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

def collect_run (input payload suffix : Bits) (output : List Symbol) :
    EvalsToInTime computer.step (cfg .collectSuffix input payload suffix output)
      (some (cfg .flushSuffix [] payload (input.reverse ++ suffix) output))
      (input.length + 1) := by
  induction input generalizing suffix with
  | nil => exact one_step _ _ (collect_nil_step payload suffix output)
  | cons b input ih =>
    let htail := ih (b :: suffix)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      collect_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def flushSuffix_run (payload suffix : Bits) (output : List Symbol) :
    EvalsToInTime computer.step (cfg .flushSuffix [] payload suffix output)
      (some (cfg .flushPayload [] payload []
        (.delimiter :: (suffix.reverse.map .bit ++ output))))
      (suffix.length + 1) := by
  induction suffix generalizing output with
  | nil => exact one_step _ _ (flushSuffix_nil_step payload output)
  | cons b suffix ih =>
    let htail := ih (.bit b :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      flushSuffix_cons_step, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def flushPayload_run (payload : Bits) (output : List Symbol) :
    EvalsToInTime computer.step (cfg .flushPayload [] payload [] output)
      (some (haltList computer (.success :: (payload.reverse.map .bit ++ output))))
      (payload.length + 1) := by
  induction payload generalizing output with
  | nil => exact one_step _ _ (flushPayload_nil_step output)
  | cons b payload ih =>
    let htail := ih (.bit b :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      flushPayload_cons_step, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def failure_run (payload : Bits) :
    EvalsToInTime computer.step (cfg .failure [] payload [] [])
      (some (haltList computer [.failure])) (payload.length + 1) := by
  induction payload with
  | nil => exact one_step _ _ failure_nil_step
  | cons b payload ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      failure_cons_step] using ih.evals_in_steps

def success_run (input payload : Bits) :
    EvalsToInTime computer.step (cfg .collectSuffix input payload [] [])
      (some (haltList computer (encodeOutput (some (payload.reverse, input)))))
      (2 * input.length + payload.length + 3) := by
  have hc : EvalsToInTime computer.step (cfg .collectSuffix input payload [] [])
      (some (cfg .flushSuffix [] payload input.reverse [])) (input.length + 1) := by
    simpa only [List.append_nil] using collect_run input payload [] []
  have hs : EvalsToInTime computer.step (cfg .flushSuffix [] payload input.reverse [])
      (some (cfg .flushPayload [] payload [] (.delimiter :: input.map .bit)))
      (input.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      flushSuffix_run payload input.reverse []
  let hp := flushPayload_run payload (.delimiter :: input.map .bit)
  let hcs := EvalsToInTime.trans computer.step _ _ _ _ _ hc hs
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hcs hp
  exact widen h (by omega)

def extendPayload (previous : Bits) (result : Option (Bits × Bits)) : Option (Bits × Bits) :=
  (fun ps => (previous.reverse ++ ps.1, ps.2)) <$> result

@[simp]
theorem extendPayload_nil (result : Option (Bits × Bits)) : extendPayload [] result = result := by
  cases result with
  | none => rfl
  | some ps => rcases ps with ⟨payload, suffix⟩; rfl

theorem extendPayload_cons (previous : Bits) (b : Bool) (result : Option (Bits × Bits)) :
    extendPayload (b :: previous) result =
      extendPayload previous ((fun ps => (b :: ps.1, ps.2)) <$> result) := by
  cases result with
  | none => rfl
  | some ps =>
    rcases ps with ⟨payload, suffix⟩
    simp [extendPayload, List.reverse_cons, List.append_assoc]

def pair_run (b : Bool) (input payload : Bits) :
    EvalsToInTime computer.step (cfg .tag (true :: b :: input) payload [] [])
      (some (cfg .tag input (b :: payload) [] [])) 2 where
  steps := 2
  evals_in_steps := by
    simp only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      tag_true_step, value_cons_step, Function.iterate_zero_apply]
  steps_le_m := le_refl _

def odd_run (payload : Bits) :
    EvalsToInTime computer.step (cfg .tag [true] payload [] [])
      (some (cfg .failure [] payload [] [])) 2 where
  steps := 2
  evals_in_steps := by
    simp only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      tag_true_step, value_nil_step, Function.iterate_zero_apply]
  steps_le_m := le_refl _

def parse_run (input payload : Bits) :
    EvalsToInTime computer.step (cfg .tag input payload [] [])
      (some (haltList computer
        (encodeOutput (extendPayload payload (PrefixCodec.parseFramedBits input)))))
      (2 * input.length + payload.length + 2) := by
  cases input with
  | nil =>
    let h := EvalsToInTime.trans computer.step _ _ _ _ _
      (one_step _ _ (tag_nil_step payload)) (failure_run payload)
    exact widen h (by simp)
  | cons tag input =>
    cases tag with
    | false =>
      let h := EvalsToInTime.trans computer.step _ _ _ _ _
        (one_step _ _ (tag_false_step input payload)) (success_run input payload)
      have hb := widen h (show 2 * input.length + payload.length + 3 + 1 ≤
          2 * (false :: input).length + payload.length + 2 by simp; omega)
      simpa [PrefixCodec.parseFramedBits, extendPayload] using hb
    | true =>
      cases input with
      | nil =>
        let h := EvalsToInTime.trans computer.step _ _ _ _ _ (odd_run payload) (failure_run payload)
        exact widen h (by simp; omega)
      | cons b input =>
        let ht := parse_run input (b :: payload)
        let h := EvalsToInTime.trans computer.step _ _ _ _ _ (pair_run b input payload) ht
        have hb := widen h (show (2 * input.length + (b :: payload).length + 2) + 2 ≤
            2 * (true :: b :: input).length + payload.length + 2 by simp; omega)
        simpa only [PrefixCodec.parseFramedBits, extendPayload_cons] using hb
termination_by structural input

def computer_outputs (input : Bits) :
    TM2OutputsInTime computer input
      (some (encodeOutput (PrefixCodec.bits.parse input))) (2 * input.length + 2) := by
  change EvalsToInTime computer.step (initList computer input)
    (some (haltList computer (encodeOutput (PrefixCodec.bits.parse input)))) (2 * input.length + 2)
  rw [init_eq_cfg]
  have h := parse_run input []
  simpa only [extendPayload_nil, List.length_nil, Nat.add_zero,
    PrefixCodec.bits] using h

end UnframingMachine

noncomputable def parseFramedBitsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding UnframingMachine.outputEncoding PrefixCodec.bits.parse where
  tm := UnframingMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    change TM2OutputsInTime UnframingMachine.computer (input.map id)
      (some ((UnframingMachine.encodeOutput (PrefixCodec.bits.parse input)).map id))
      ((2 * Polynomial.X + 2).eval input.length)
    simpa using UnframingMachine.computer_outputs input

theorem polynomialTime_parseFramedBits :
    PolynomialTime bitsEncoding UnframingMachine.outputEncoding PrefixCodec.bits.parse :=
  ⟨parseFramedBitsComputableInPolyTime⟩

end ImpDichotomy.Complexity

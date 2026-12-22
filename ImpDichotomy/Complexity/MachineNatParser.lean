import ImpDichotomy.Complexity.MachineCanonicalNat
import ImpDichotomy.Complexity.MachineUnframing

/-!
# An actual machine for the binary-natural prefix parser

After bit unframing, a finite-state pass checks the canonical payload and
retains the suffix. The numeric result is represented by those same binary
digits; no unbounded numeric value occurs in the finite machine state.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace NatParserMachine

open UnframingMachine (Symbol)

def checkedPair : Option (Bits × Bits) → Option (ℕ × Bits)
  | none => none
  | some (payload, suffix) =>
    if canonicalNatBits payload then some (decodeNat payload, suffix) else none

def encodeOutput : Option (ℕ × Bits) → List Symbol
  | none => [.failure]
  | some (n, suffix) =>
    .success :: ((encodeNat n).map .bit ++ .delimiter :: suffix.map .bit)

def decodeOutput (tokens : List Symbol) : Option (Option (ℕ × Bits)) := do
  let result ← UnframingMachine.decodeOutput tokens
  match result with
  | none => pure none
  | some (payload, suffix) =>
    if canonicalNatBits payload then pure (some (decodeNat payload, suffix)) else none

@[simp]
theorem decodeOutput_encodeOutput (result : Option (ℕ × Bits)) :
    decodeOutput (encodeOutput result) = some result := by
  cases result with
  | none => rfl
  | some ps =>
    rcases ps with ⟨n, suffix⟩
    change decodeOutput (UnframingMachine.encodeOutput (some (encodeNat n, suffix))) = _
    simp [decodeOutput, canonicalNatBits_encode]

def outputEncoding : FinEncoding (Option (ℕ × Bits)) where
  Γ := Symbol
  encode := encodeOutput
  decode := decodeOutput
  decode_encode := decodeOutput_encodeOutput
  ΓFin := inferInstance

theorem nat_parse_eq_checkedPair (input : Bits) :
    PrefixCodec.nat.parse input = checkedPair (PrefixCodec.bits.parse input) := by
  cases hp : PrefixCodec.parseFramedBits input with
  | none => simp [PrefixCodec.nat, PrefixCodec.bits, checkedPair, hp]
  | some ps =>
    rcases ps with ⟨payload, suffix⟩
    simp [PrefixCodec.nat, PrefixCodec.bits, checkedPair, hp,
      encodeNat_decode_eq_iff_canonical]

inductive Mode
  | start
  | payload
  | suffix
  | bad
  deriving DecidableEq, Fintype

structure Control where
  mode : Mode
  last : Bool
  deriving DecidableEq, Fintype

def initial : Control := ⟨.start, true⟩

def advance (control : Control) (symbol : Symbol) : Control :=
  match control.mode, symbol with
  | .start, .success => ⟨.payload, true⟩
  | .payload, .bit b => ⟨.payload, b⟩
  | .payload, .delimiter => ⟨.suffix, control.last⟩
  | .suffix, .bit _ => control
  | _, _ => ⟨.bad, false⟩

def accepted (control : Control) : Bool := decide (control.mode = .suffix) && control.last

theorem scan_payload (payload : Bits) (last : Bool) :
    (payload.map Symbol.bit).foldl advance ⟨.payload, last⟩ =
      ⟨.payload, payload.getLast?.getD last⟩ := by
  induction payload generalizing last with
  | nil => rfl
  | cons b payload ih =>
    simpa only [List.map_cons, List.foldl_cons, advance, List.getLast?_cons,
      Option.getD_some] using ih b

theorem scan_suffix (suffix : Bits) (last : Bool) :
    (suffix.map Symbol.bit).foldl advance ⟨.suffix, last⟩ = ⟨.suffix, last⟩ := by
  induction suffix with
  | nil => rfl
  | cons b suffix ih => exact ih

theorem accepted_encodeOutput (result : Option (Bits × Bits)) :
    accepted ((UnframingMachine.encodeOutput result).foldl advance initial) =
      match result with | none => false | some (payload, _) => canonicalNatBits payload := by
  cases result with
  | none => rfl
  | some ps =>
    rcases ps with ⟨payload, suffix⟩
    simp [UnframingMachine.encodeOutput, List.foldl_append, initial, advance,
      scan_payload, scan_suffix, accepted, canonicalNatBits]

def filterTokens (tokens : List Symbol) : List Symbol :=
  if accepted (tokens.foldl advance initial) then tokens else [.failure]

theorem filterTokens_encodeOutput (result : Option (Bits × Bits)) :
    filterTokens (UnframingMachine.encodeOutput result) = encodeOutput (checkedPair result) := by
  rw [filterTokens, accepted_encodeOutput]
  cases result with
  | none => rfl
  | some ps =>
    rcases ps with ⟨payload, suffix⟩
    cases hc : canonicalNatBits payload with
    | false => simp [checkedPair, hc, encodeOutput]
    | true => simp [checkedPair, hc, encodeOutput, UnframingMachine.encodeOutput,
        encodeNat_decode_of_canonical payload hc]

inductive Stack
  | input
  | temporary
  | output
  deriving DecidableEq, Fintype

inductive Label
  | scan
  | flush
  | discard
  deriving DecidableEq, Fintype

def finishLabel (control : Control) : Label := if accepted control then .flush else .discard

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Symbol
  Λ := Label
  main := .scan
  σ := Control × Option Symbol
  initialState := (initial, none)
  m
    | .scan => .pop .input (fun state head => (state.1, head))
        (.branch (fun state => state.2.isSome)
          (.push .temporary (fun state => state.2.getD .failure)
            (.load (fun state => (advance state.1 (state.2.getD .failure), none))
              (.goto (fun _ => .scan))))
          (.branch (fun state => accepted state.1)
            (.load (fun _ => (initial, none)) (.goto (fun _ => .flush)))
            (.load (fun _ => (initial, none)) (.goto (fun _ => .discard)))))
    | .flush => .pop .temporary (fun _ head => (initial, head))
        (.branch (fun state => state.2.isSome)
          (.push .output (fun state => state.2.getD .failure)
            (.load (fun _ => (initial, none)) (.goto (fun _ => .flush))))
          (.load (fun _ => (initial, none)) .halt))
    | .discard => .pop .temporary (fun _ head => (initial, head))
        (.branch (fun state => state.2.isSome)
          (.load (fun _ => (initial, none)) (.goto (fun _ => .discard)))
          (.push .output (fun _ => .failure) (.load (fun _ => (initial, none)) .halt)))

def cfg (label : Label) (control : Control) (input temporary output : List Symbol) :
    computer.Cfg where
  l := some label
  var := (control, none)
  stk
    | .input => input
    | .temporary => temporary
    | .output => output

theorem init_eq_cfg (input : List Symbol) :
    initList computer input = cfg .scan initial input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step (control : Control) (s : Symbol) (input temporary output : List Symbol) :
    computer.step (cfg .scan control (s :: input) temporary output) =
      some (cfg .scan (advance control s) input (s :: temporary) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_nil_step (control : Control) (temporary output : List Symbol) :
    computer.step (cfg .scan control [] temporary output) =
      some (cfg (finishLabel control) initial [] temporary output) := by
  rcases control with ⟨mode, last⟩
  cases mode <;> cases last <;>
    (apply congrArg some; apply MachineEmbedding.cfg_ext
     · rfl
     · rfl
     · funext k; cases k <;> rfl)

theorem flush_cons_step (s : Symbol) (temporary output : List Symbol) :
    computer.step (cfg .flush initial [] (s :: temporary) output) =
      some (cfg .flush initial [] temporary (s :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flush_nil_step (output : List Symbol) :
    computer.step (cfg .flush initial [] [] output) = some (haltList computer output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem discard_cons_step (s : Symbol) (temporary output : List Symbol) :
    computer.step (cfg .discard initial [] (s :: temporary) output) =
      some (cfg .discard initial [] temporary output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem discard_nil_step (output : List Symbol) :
    computer.step (cfg .discard initial [] [] output) =
      some (haltList computer (.failure :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def scan_run (control : Control) (input temporary output : List Symbol) :
    EvalsToInTime computer.step (cfg .scan control input temporary output)
      (some (cfg (finishLabel (input.foldl advance control)) initial []
        (input.reverse ++ temporary) output)) (input.length + 1) := by
  induction input generalizing control temporary with
  | nil => exact ⟨⟨1, scan_nil_step control temporary output⟩, le_refl _⟩
  | cons s input ih =>
    let htail := ih (advance control s) (s :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      scan_cons_step, List.foldl_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def flush_run (temporary output : List Symbol) :
    EvalsToInTime computer.step (cfg .flush initial [] temporary output)
      (some (haltList computer (temporary.reverse ++ output))) (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, flush_nil_step output⟩, le_refl _⟩
  | cons s temporary ih =>
    let htail := ih (s :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      flush_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def discard_run (temporary output : List Symbol) :
    EvalsToInTime computer.step (cfg .discard initial [] temporary output)
      (some (haltList computer (.failure :: output))) (temporary.length + 1) := by
  induction temporary with
  | nil => exact ⟨⟨1, discard_nil_step output⟩, le_refl _⟩
  | cons s temporary ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      discard_cons_step] using ih.evals_in_steps

def finish_run (control : Control) (temporary output : List Symbol) :
    EvalsToInTime computer.step (cfg (finishLabel control) initial [] temporary output)
      (some (haltList computer (if accepted control then temporary.reverse ++ output
        else .failure :: output))) (temporary.length + 1) := by
  cases hc : accepted control with
  | false => simpa only [finishLabel, hc, Bool.false_eq_true, ↓reduceIte] using
      discard_run temporary output
  | true => simpa only [finishLabel, hc, ↓reduceIte] using flush_run temporary output

def computer_outputs (input : List Symbol) :
    TM2OutputsInTime computer input (some (filterTokens input)) (2 * input.length + 2) := by
  have hscan : EvalsToInTime computer.step (initList computer input)
      (some (cfg (finishLabel (input.foldl advance initial)) initial [] input.reverse []))
        (input.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using scan_run initial input [] []
  have hfinish : EvalsToInTime computer.step
      (cfg (finishLabel (input.foldl advance initial)) initial [] input.reverse [])
      (some (haltList computer (filterTokens input))) (input.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse, filterTokens] using
      finish_run (input.foldl advance initial) input.reverse []
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hscan hfinish
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  omega

noncomputable def checkedPairComputableInPolyTime :
    TM2ComputableInPolyTime UnframingMachine.outputEncoding outputEncoding checkedPair where
  tm := computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun result := by
    change TM2OutputsInTime computer ((UnframingMachine.encodeOutput result).map id)
      (some ((encodeOutput (checkedPair result)).map id))
      ((2 * Polynomial.X + 2).eval (UnframingMachine.encodeOutput result).length)
    simpa only [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, filterTokens_encodeOutput] using
        computer_outputs (UnframingMachine.encodeOutput result)

end NatParserMachine

/-- A genuine polynomial-time machine for the project's actual natural parser. -/
noncomputable def natPrefixParserComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding NatParserMachine.outputEncoding PrefixCodec.nat.parse := by
  have h := MachineComposition.comp parseFramedBitsComputableInPolyTime
    NatParserMachine.checkedPairComputableInPolyTime
  have heq : NatParserMachine.checkedPair ∘ PrefixCodec.bits.parse = PrefixCodec.nat.parse :=
    funext (fun input => (NatParserMachine.nat_parse_eq_checkedPair input).symm)
  rw [heq] at h
  exact h

theorem polynomialTime_natPrefixParser :
    PolynomialTime bitsEncoding NatParserMachine.outputEncoding PrefixCodec.nat.parse :=
  ⟨natPrefixParserComputableInPolyTime⟩

end ImpDichotomy.Complexity

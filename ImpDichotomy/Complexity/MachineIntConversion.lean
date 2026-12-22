import ImpDichotomy.Complexity.MachineIntEncoding
import ImpDichotomy.Complexity.MachineIntParser

/-!
# From predecessor magnitudes to absolute magnitudes

The integer parser emits `Int.negSucc n` as a sign followed by the binary
word for `n`. This machine increments precisely the negative payload and
retains the separator and suffix, giving the actual absolute magnitude.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace IntParserMachine

def dataEncoding : FinEncoding (ℤ × Bits) where
  Γ := PairSymbol
  encode := encodeData
  decode := decodeData
  decode_encode := decodeData_encodeData
  ΓFin := inferInstance

end IntParserMachine

namespace IntMagnitudeMachine

def encodeData (result : ℤ × Bits) : List PairSymbol :=
  (encode result.1).map .bit ++ .separator :: result.2.map .bit

def decodeData (word : List PairSymbol) : Option (ℤ × Bits) := do
  let (number, suffix) ← decodePairSymbols word
  let z ← decode number
  pure (z, suffix)

@[simp] theorem decodeData_encodeData (result : ℤ × Bits) :
    decodeData (encodeData result) = some result := by
  rcases result with ⟨z, suffix⟩
  simp [decodeData, encodeData, decodePairSymbols_encode]

def dataEncoding : FinEncoding (ℤ × Bits) where
  Γ := PairSymbol
  encode := encodeData
  decode := decodeData
  decode_encode := decodeData_encodeData
  ΓFin := inferInstance

end IntMagnitudeMachine

namespace IntConversionMachine

inductive Stack
  | input | temporary | output
  deriving DecidableEq, Fintype

inductive Label
  | start | scan | suffix | reverse
  deriving DecidableEq, Fintype

abbrev Control := Bool × Option PairSymbol

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := PairSymbol
  Γk₀Fin := inferInstance
  Λ := Label
  main := .start
  σ := Control
  initialState := (false, none)
  m
    | .start => .pop .input
        (fun _ token => ((NatAddMachine.tokenBit token).getD false, token))
        (.push .temporary (fun control => control.2.getD (.bit false))
          (.load (fun control => (control.1, none)) (.goto (fun _ => .scan))))
    | .scan => .pop .input (fun control token => (control.1, token))
        (.branch (fun control => (NatAddMachine.tokenBit control.2).isSome)
          (.push .temporary (fun control => .bit
              (if control.1 then !((NatAddMachine.tokenBit control.2).getD false)
                else (NatAddMachine.tokenBit control.2).getD false))
            (.load (fun control => (control.1 && (NatAddMachine.tokenBit control.2).getD false, none))
              (.goto (fun _ => .scan))))
          (.branch Prod.fst
            (.push .temporary (fun _ => .bit true)
              (.push .temporary (fun _ => .separator)
                (.load (fun _ => (false, none)) (.goto (fun _ => .suffix)))))
            (.push .temporary (fun _ => .separator)
              (.load (fun _ => (false, none)) (.goto (fun _ => .suffix))))))
    | .suffix => .pop .input (fun _ token => (false, token))
        (.branch (fun control => control.2.isSome)
          (.push .temporary (fun control => control.2.getD .separator)
            (.load (fun _ => (false, none)) (.goto (fun _ => .suffix))))
          (.load (fun _ => (false, none)) (.goto (fun _ => .reverse))))
    | .reverse => .pop .temporary (fun _ token => (false, token))
        (.branch (fun control => control.2.isSome)
          (.push .output (fun control => control.2.getD .separator)
            (.load (fun _ => (false, none)) (.goto (fun _ => .reverse))))
          (.load (fun _ => (false, none)) .halt))

def cfg (label : Label) (carry : Bool) (input temporary output : List PairSymbol) : computer.Cfg where
  l := some label
  var := (carry, none)
  stk
    | .input => input
    | .temporary => temporary
    | .output => output

macro "prove_int_conversion_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k <;> rfl))

theorem init_eq_cfg (input : List PairSymbol) :
    initList computer input = cfg .start false input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem start_step (sign : Bool) (input : List PairSymbol) :
    computer.step (cfg .start false (.bit sign :: input) [] []) =
      some (cfg .scan sign input [.bit sign] []) := by prove_int_conversion_step

theorem scan_cons_step (carry bit : Bool) (input temporary output : List PairSymbol) :
    computer.step (cfg .scan carry (.bit bit :: input) temporary output) =
      some (cfg .scan (carry && bit) input (.bit (if carry then !bit else bit) :: temporary) output) := by
  prove_int_conversion_step

theorem scan_separator_step (carry : Bool) (suffix temporary output : List PairSymbol) :
    computer.step (cfg .scan carry (.separator :: suffix) temporary output) =
      some (cfg .suffix false suffix
        (.separator :: ((IncrementMachine.withCarry carry []).map .bit).reverse ++ temporary) output) := by
  cases carry <;> prove_int_conversion_step

theorem suffix_cons_step (token : PairSymbol) (input temporary output : List PairSymbol) :
    computer.step (cfg .suffix false (token :: input) temporary output) =
      some (cfg .suffix false input (token :: temporary) output) := by prove_int_conversion_step

theorem suffix_nil_step (temporary output : List PairSymbol) :
    computer.step (cfg .suffix false [] temporary output) =
      some (cfg .reverse false [] temporary output) := by prove_int_conversion_step

theorem reverse_cons_step (token : PairSymbol) (temporary output : List PairSymbol) :
    computer.step (cfg .reverse false [] (token :: temporary) output) =
      some (cfg .reverse false [] temporary (token :: output)) := by prove_int_conversion_step

theorem reverse_nil_step (output : List PairSymbol) :
    computer.step (cfg .reverse false [] [] output) = some (haltList computer output) := by
  prove_int_conversion_step

private def oneStep {start finish : computer.Cfg} (h : computer.step start = some finish) :
    EvalsToInTime computer.step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

def scan_run (carry : Bool) (payload : Bits) (suffix temporary output : List PairSymbol) :
    EvalsToInTime computer.step
      (cfg .scan carry (payload.map .bit ++ .separator :: suffix) temporary output)
      (some (cfg .suffix false suffix
        (.separator :: ((IncrementMachine.withCarry carry payload).map .bit).reverse ++ temporary) output))
      (payload.length + 1) := by
  induction payload generalizing carry temporary with
  | nil => exact oneStep (scan_separator_step _ _ _ _)
  | cons bit payload ih =>
    let htail := ih (carry && bit) (.bit (if carry then !bit else bit) :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, List.cons_append, scan_cons_step, IncrementMachine.withCarry_cons,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def suffix_run (suffix temporary output : List PairSymbol) :
    EvalsToInTime computer.step (cfg .suffix false suffix temporary output)
      (some (cfg .reverse false [] (suffix.reverse ++ temporary) output)) (suffix.length + 1) := by
  induction suffix generalizing temporary with
  | nil => exact oneStep (suffix_nil_step _ _)
  | cons token suffix ih =>
    let htail := ih (token :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      suffix_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def reverse_run (temporary output : List PairSymbol) :
    EvalsToInTime computer.step (cfg .reverse false [] temporary output)
      (some (haltList computer (temporary.reverse ++ output))) (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact oneStep (reverse_nil_step _)
  | cons token temporary ih =>
    let htail := ih (token :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def computer_outputs (sign : Bool) (payload suffix : Bits) :
    TM2OutputsInTime computer (.bit sign :: payload.map .bit ++ .separator :: suffix.map .bit)
      (some (.bit sign :: (IncrementMachine.withCarry sign payload).map .bit ++ .separator :: suffix.map .bit))
      (3 * (payload.length + suffix.length + 2) + 3) := by
  have hstart : EvalsToInTime computer.step
      (initList computer (.bit sign :: payload.map .bit ++ .separator :: suffix.map .bit))
      (some (cfg .scan sign (payload.map .bit ++ .separator :: suffix.map .bit) [.bit sign] [])) 1 := by
    rw [init_eq_cfg]
    exact oneStep (start_step _ _)
  have hs := scan_run sign payload (suffix.map .bit) [.bit sign] []
  have ht := suffix_run (suffix.map .bit)
    (.separator :: ((IncrementMachine.withCarry sign payload).map .bit).reverse ++ [.bit sign]) []
  have hr : EvalsToInTime computer.step
      (cfg .reverse false []
        ((suffix.map .bit).reverse ++
          (.separator :: ((IncrementMachine.withCarry sign payload).map .bit).reverse ++ [.bit sign])) [])
      (some (haltList computer
        (.bit sign :: (IncrementMachine.withCarry sign payload).map .bit ++ .separator :: suffix.map .bit)))
      ((IncrementMachine.withCarry sign payload).length + suffix.length + 3) := by
    have hword : ((suffix.map PairSymbol.bit).reverse ++
        (PairSymbol.separator :: ((IncrementMachine.withCarry sign payload).map PairSymbol.bit).reverse ++
          [PairSymbol.bit sign])).reverse =
        PairSymbol.bit sign :: (IncrementMachine.withCarry sign payload).map PairSymbol.bit ++
          PairSymbol.separator :: suffix.map PairSymbol.bit := by
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    have hlength : ((suffix.map PairSymbol.bit).reverse ++
        (PairSymbol.separator :: ((IncrementMachine.withCarry sign payload).map PairSymbol.bit).reverse ++
          [PairSymbol.bit sign])).length + 1 =
        (IncrementMachine.withCarry sign payload).length + suffix.length + 3 := by simp; omega
    have hreverse := reverse_run ((suffix.map .bit).reverse ++
      (.separator :: ((IncrementMachine.withCarry sign payload).map .bit).reverse ++ [.bit sign])) []
    rw [hword, hlength] at hreverse
    simpa only [List.append_nil] using hreverse
  have h1 := EvalsToInTime.trans computer.step _ _ _ _ _ hstart hs
  have h2 := EvalsToInTime.trans computer.step _ _ _ _ _ h1 ht
  have h := EvalsToInTime.trans computer.step _ _ _ _ _ h2 hr
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hlength := IncrementMachine.withCarry_length_le sign payload
  simp only [List.length_map]
  omega

end IntConversionMachine

/-- Converts the parser's negative predecessor magnitude to the true absolute
magnitude, while retaining its arbitrary bit suffix. -/
noncomputable def intMagnitudeFromParserDataComputableInPolyTime :
    TM2ComputableInPolyTime IntParserMachine.dataEncoding IntMagnitudeMachine.dataEncoding
      (id : ℤ × Bits → ℤ × Bits) where
  tm := IntConversionMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3 * Polynomial.X + 3
  outputsFun result := by
    change TM2OutputsInTime IntConversionMachine.computer ((IntParserMachine.encodeData result).map id)
      (some ((IntMagnitudeMachine.encodeData result).map id))
      ((3 * Polynomial.X + 3).eval (IntParserMachine.encodeData result).length)
    rcases result with ⟨z, suffix⟩
    cases z with
    | ofNat n =>
      simpa [IntParserMachine.encodeData, IntParserMachine.unsignedWord,
        IntMagnitudeMachine.encodeData, IntMagnitudeMachine.encode, IntMagnitudeMachine.negative,
        IncrementMachine.withCarry, Nat.add_assoc] using
        IntConversionMachine.computer_outputs false (encodeNat n) suffix
    | negSucc n =>
      simpa [IntParserMachine.encodeData, IntParserMachine.unsignedWord,
        IntMagnitudeMachine.encodeData, IntMagnitudeMachine.encode, IntMagnitudeMachine.negative,
        IncrementMachine.withCarry, IncrementMachine.increment_encodeNat, Nat.add_assoc] using
        IntConversionMachine.computer_outputs true (encodeNat n) suffix

theorem polynomialTime_intMagnitudeFromParserData :
    PolynomialTime IntParserMachine.dataEncoding IntMagnitudeMachine.dataEncoding
      (id : ℤ × Bits → ℤ × Bits) := ⟨intMagnitudeFromParserDataComputableInPolyTime⟩

end ImpDichotomy.Complexity

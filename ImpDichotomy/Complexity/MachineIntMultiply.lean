import ImpDichotomy.Complexity.MachineIntEncoding

/-!
# Signed multiplication on a finite TM2 program

The wrapper stores both signs on a finite-alphabet stack, strips them from
the delimited magnitude pair, and executes the checked natural multiplier.
Its continuation prefixes the xor sign, normalizing the sign of zero.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace IntMultiplyMachine

inductive WorkStack
  | input
  | temporary
  | signs
  deriving DecidableEq, Fintype

inductive WorkLabel
  | firstSign
  | scanLeft
  | secondSign
  | scanRight
  | restore
  | finish
  deriving DecidableEq, Fintype

def workAlphabet : WorkStack → Type
  | .input | .temporary => PairSymbol
  | .signs => Bool

abbrev Stack := NatMultiplyMachine.Stack ⊕ WorkStack
abbrev Label := NatMultiplyMachine.Label ⊕ WorkLabel
def alphabet : Stack → Type := StackFrame.alphabet NatMultiplyMachine.alphabet workAlphabet

def go (label : WorkLabel) : TM2.Stmt alphabet Label NatAddMachine.Control :=
  .load (fun _ => NatAddMachine.initial) (.goto (fun _ => .inr label))

def computer : FinTM2 where
  K := Stack
  k₀ := .inr .input
  k₁ := .inl (.inl .output)
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype PairSymbol)
  Λ := Label
  main := .inr .firstSign
  σ := NatAddMachine.Control
  initialState := NatAddMachine.initial
  m
    | .inl label => StackFrame.compile (Δ := workAlphabet) .finish (NatMultiplyMachine.computer.m label)
    | .inr .firstSign => .pop (.inr .input)
        (fun state token => { state with left := NatAddMachine.tokenBit token })
        (.push (.inr .signs) (fun state => state.left.getD false) (go .scanLeft))
    | .inr .scanLeft => .pop (.inr .input) (fun state token => { state with token := token })
        (.branch (fun state => (NatAddMachine.tokenBit state.token).isSome)
          (.push (.inr .temporary) (fun state => .bit ((NatAddMachine.tokenBit state.token).getD false))
            (go .scanLeft))
          (.push (.inr .temporary) (fun _ => .separator) (go .secondSign)))
    | .inr .secondSign => .pop (.inr .input)
        (fun state token => { state with left := NatAddMachine.tokenBit token })
        (.push (.inr .signs) (fun state => state.left.getD false) (go .scanRight))
    | .inr .scanRight => .pop (.inr .input) (fun state token => { state with token := token })
        (.branch (fun state => (NatAddMachine.tokenBit state.token).isSome)
          (.push (.inr .temporary) (fun state => .bit ((NatAddMachine.tokenBit state.token).getD false))
            (go .scanRight))
          (go .restore))
    | .inr .restore => .pop (.inr .temporary) (fun state token => { state with token := token })
        (.branch (fun state => state.token.isSome)
          (.push (.inl (.inr .input)) (fun state => state.token.getD .separator) (go .restore))
          (.load (fun _ => NatAddMachine.initial) (.goto (fun _ => .inl NatMultiplyMachine.computer.main))))
    | .inr .finish => .pop (.inr .signs) (fun state sign => { state with right := sign })
        (.pop (.inr .signs) (fun state sign => { state with left := sign })
          (.peek (.inl (.inl .output)) (fun state head => { state with carry := head.isSome })
            (.push (.inl (.inl .output))
              (fun state => state.carry && Bool.xor (state.left.getD false) (state.right.getD false))
              (.load (fun _ => NatAddMachine.initial) .halt))))

def workFrame (input temporary : List PairSymbol) (signs : Bits) :
    ∀ k, List (workAlphabet k)
  | .input => input
  | .temporary => temporary
  | .signs => signs

def sourceStacks (input : List PairSymbol) (output : Bits) :
    ∀ k, List (NatMultiplyMachine.alphabet k)
  | .inl .input => []
  | .inl .temporary => []
  | .inl .left => []
  | .inl .sum => []
  | .inl .output => output
  | .inr .input => input
  | .inr .digits => []
  | .inr .multiplicand => []
  | .inr .restore => []

def cfg (label : Label) (input temporary : List PairSymbol) (signs : Bits)
    (sourceInput : List PairSymbol) (output : Bits) : computer.Cfg where
  l := some label
  var := NatAddMachine.initial
  stk := StackFrame.joinStacks (sourceStacks sourceInput output) (workFrame input temporary signs)

macro "prove_int_mul_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k with
               | inl k => cases k with
                 | inl k => cases k <;> rfl
                 | inr k => cases k <;> rfl
               | inr k => cases k <;> rfl))

theorem init_eq_cfg (input : List PairSymbol) :
    initList computer input = cfg (.inr .firstSign) input [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl

theorem firstSign_step (sign : Bool) (input : List PairSymbol) :
    computer.step (cfg (.inr .firstSign) (.bit sign :: input) [] [] [] []) =
      some (cfg (.inr .scanLeft) input [] [sign] [] []) := by prove_int_mul_step

theorem scanLeft_cons_step (bit : Bool) (input temporary : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .scanLeft) (.bit bit :: input) temporary signs [] []) =
      some (cfg (.inr .scanLeft) input (.bit bit :: temporary) signs [] []) := by prove_int_mul_step

theorem scanLeft_separator_step (input temporary : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .scanLeft) (.separator :: input) temporary signs [] []) =
      some (cfg (.inr .secondSign) input (.separator :: temporary) signs [] []) := by prove_int_mul_step

theorem secondSign_step (sign : Bool) (input temporary : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .secondSign) (.bit sign :: input) temporary signs [] []) =
      some (cfg (.inr .scanRight) input temporary (sign :: signs) [] []) := by prove_int_mul_step

theorem scanRight_cons_step (bit : Bool) (input temporary : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .scanRight) (.bit bit :: input) temporary signs [] []) =
      some (cfg (.inr .scanRight) input (.bit bit :: temporary) signs [] []) := by prove_int_mul_step

theorem scanRight_nil_step (temporary : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .scanRight) [] temporary signs [] []) =
      some (cfg (.inr .restore) [] temporary signs [] []) := by prove_int_mul_step

theorem restore_cons_step (token : PairSymbol) (temporary sourceInput : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .restore) [] (token :: temporary) signs sourceInput []) =
      some (cfg (.inr .restore) [] temporary signs (token :: sourceInput) []) := by prove_int_mul_step

theorem restore_nil_step (sourceInput : List PairSymbol) (signs : Bits) :
    computer.step (cfg (.inr .restore) [] [] signs sourceInput []) =
      some (cfg (.inl NatMultiplyMachine.computer.main) [] [] signs sourceInput []) := by prove_int_mul_step

theorem finish_step (leftSign rightSign : Bool) (output : Bits) :
    computer.step (cfg (.inr .finish) [] [] [rightSign, leftSign] [] output) =
      some (haltList computer (IntMagnitudeMachine.signProduct leftSign rightSign output :: output)) := by
  cases output with
  | nil => prove_int_mul_step
  | cons bit rest => prove_int_mul_step

def scanLeft_run (left : Bits) (right temporary : List PairSymbol) (signs : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .scanLeft) (left.map .bit ++ .separator :: right) temporary signs [] [])
      (some (cfg (.inr .secondSign) right (.separator :: left.reverse.map .bit ++ temporary) signs [] []))
      (left.length + 1) := by
  induction left generalizing temporary with
  | nil => exact ⟨⟨1, scanLeft_separator_step _ _ _⟩, le_refl _⟩
  | cons bit left ih =>
    let htail := ih (.bit bit :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, List.cons_append, scanLeft_cons_step, List.reverse_cons,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def scanRight_run (right : Bits) (temporary : List PairSymbol) (signs : Bits) :
    EvalsToInTime computer.step (cfg (.inr .scanRight) (right.map .bit) temporary signs [] [])
      (some (cfg (.inr .restore) [] (right.reverse.map .bit ++ temporary) signs [] []))
      (right.length + 1) := by
  induction right generalizing temporary with
  | nil => exact ⟨⟨1, scanRight_nil_step _ _⟩, le_refl _⟩
  | cons bit right ih =>
    let htail := ih (.bit bit :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, scanRight_cons_step, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def restore_run (temporary sourceInput : List PairSymbol) (signs : Bits) :
    EvalsToInTime computer.step (cfg (.inr .restore) [] temporary signs sourceInput [])
      (some (cfg (.inl NatMultiplyMachine.computer.main) [] [] signs
        (temporary.reverse ++ sourceInput) [])) (temporary.length + 1) := by
  induction temporary generalizing sourceInput with
  | nil => exact ⟨⟨1, restore_nil_step _ _⟩, le_refl _⟩
  | cons token temporary ih =>
    let htail := ih (token :: sourceInput)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restore_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

theorem lifted_initial (input : List PairSymbol) (signs : Bits) :
    StackFrame.liftCfg (workFrame [] [] signs) .finish (initList NatMultiplyMachine.computer input) =
      cfg (.inl NatMultiplyMachine.computer.main) [] [] signs input [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl

theorem lifted_halt (output signs : Bits) :
    StackFrame.liftCfg (workFrame [] [] signs) .finish (haltList NatMultiplyMachine.computer output) =
      cfg (.inr .finish) [] [] signs [] output := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl

def multiply_run (left right signs : Bits) :
    EvalsToInTime computer.step
      (cfg (.inl NatMultiplyMachine.computer.main) [] [] signs
        (left.map .bit ++ .separator :: right.map .bit) [])
      (some (cfg (.inr .finish) [] [] signs [] (NatMultiplyMachine.multiplyBits left right)))
      (100 * (left.length + right.length + 2)^3) := by
  let hsource := NatMultiplyMachine.computer_outputs left right
  have hrun := StackFrame.run (Γ := NatMultiplyMachine.alphabet) (Δ := workAlphabet)
    .finish NatMultiplyMachine.computer.m computer.m (fun _ => rfl)
    (workFrame [] [] signs) _ _ _ hsource
  rw [lifted_initial, lifted_halt] at hrun
  exact hrun

private def oneStep {start finish : computer.Cfg} (h : computer.step start = some finish) :
    EvalsToInTime computer.step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

def computer_outputs (leftSign rightSign : Bool) (left right : Bits) :
    TM2OutputsInTime computer
      (.bit leftSign :: left.map .bit ++ .separator :: .bit rightSign :: right.map .bit)
      (some (IntMagnitudeMachine.signProduct leftSign rightSign
        (NatMultiplyMachine.multiplyBits left right) :: NatMultiplyMachine.multiplyBits left right))
      (200 * (left.length + right.length + 4)^3) := by
  have hfirst : EvalsToInTime computer.step
      (initList computer (.bit leftSign :: left.map .bit ++ .separator :: .bit rightSign :: right.map .bit))
      (some (cfg (.inr .scanLeft)
        (left.map .bit ++ .separator :: .bit rightSign :: right.map .bit) [] [leftSign] [] [])) 1 := by
    rw [init_eq_cfg]
    exact oneStep (firstSign_step _ _)
  have hleft := scanLeft_run left (.bit rightSign :: right.map .bit) [] [leftSign]
  have hsecond := oneStep (secondSign_step rightSign (right.map .bit)
    (.separator :: left.reverse.map .bit ++ []) [leftSign])
  have hright := scanRight_run right (.separator :: left.reverse.map .bit ++ []) [rightSign, leftSign]
  have hrestore : EvalsToInTime computer.step
      (cfg (.inr .restore) []
        (right.reverse.map .bit ++ (.separator :: left.reverse.map .bit ++ []))
        [rightSign, leftSign] [] [])
      (some (cfg (.inl NatMultiplyMachine.computer.main) [] [] [rightSign, leftSign]
        (left.map .bit ++ .separator :: right.map .bit) []))
      (left.length + right.length + 2) := by
    have hword : (right.reverse.map PairSymbol.bit ++
        (PairSymbol.separator :: left.reverse.map PairSymbol.bit ++ [])).reverse =
        left.map PairSymbol.bit ++ PairSymbol.separator :: right.map PairSymbol.bit := by
      simp [List.reverse_append, List.reverse_cons, List.map_reverse, List.append_assoc]
    have hlength : (right.reverse.map PairSymbol.bit ++
        (PairSymbol.separator :: left.reverse.map PairSymbol.bit ++ [])).length + 1 =
        left.length + right.length + 2 := by simp; omega
    have hrestore := restore_run
      (right.reverse.map .bit ++ (.separator :: left.reverse.map .bit ++ [])) [] [rightSign, leftSign]
    rw [hword, hlength] at hrestore
    simpa only [List.append_nil] using hrestore
  let h1 := EvalsToInTime.trans computer.step _ _ _ _ _ hfirst hleft
  let h2 := EvalsToInTime.trans computer.step _ _ _ _ _ h1 hsecond
  let h3 := EvalsToInTime.trans computer.step _ _ _ _ _ h2 hright
  let h4 := EvalsToInTime.trans computer.step _ _ _ _ _ h3 hrestore
  let h5 := EvalsToInTime.trans computer.step _ _ _ _ _ h4 (multiply_run left right [rightSign, leftSign])
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ h5
    (oneStep (finish_step leftSign rightSign (NatMultiplyMachine.multiplyBits left right)))
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  let n := left.length + right.length
  have hn : 0 ≤ n := Nat.zero_le _
  change 1 + (100 * (n + 2)^3 + ((n + 2) + ((right.length + 1) +
    (1 + ((left.length + 1) + 1))))) ≤ 200 * (n + 4)^3
  have hcount : (right.length + 1) + (1 + ((left.length + 1) + 1)) = n + 4 := by
    dsimp [n]; omega
  rw [hcount]
  have hpow : (n + 2)^3 ≤ (n + 4)^3 := Nat.pow_le_pow_left (by omega) 3
  have hcube : n + 4 ≤ (n + 4)^3 := by
    have hpos : 1 ≤ n + 4 := by omega
    calc
      n + 4 ≤ (n + 4) * (n + 4) := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n + 4) hpos
      _ ≤ (n + 4) * ((n + 4) * (n + 4)) := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((n + 4) * (n + 4)) hpos
      _ = (n + 4)^3 := by ring
  omega

end IntMultiplyMachine

noncomputable def intMultiplicationComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.pairEncoding IntMagnitudeMachine.encoding
      (fun pair : ℤ × ℤ => pair.1 * pair.2) where
  tm := IntMultiplyMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 200 * (Polynomial.X + 1)^3
  outputsFun pair := by
    change TM2OutputsInTime IntMultiplyMachine.computer ((IntMagnitudeMachine.encodePair pair).map id)
      (some ((IntMagnitudeMachine.encode (pair.1 * pair.2)).map id))
      ((200 * (Polynomial.X + 1)^3).eval (IntMagnitudeMachine.encodePair pair).length)
    rw [IntMagnitudeMachine.encode_mul]
    simpa [IntMagnitudeMachine.encodePair, IntMagnitudeMachine.encode,
      NatMultiplyMachine.multiplyBits_encodeNat, IntMagnitudeMachine.signProduct_encodeNat,
      Nat.add_assoc] using
      IntMultiplyMachine.computer_outputs (IntMagnitudeMachine.negative pair.1)
        (IntMagnitudeMachine.negative pair.2) (encodeNat pair.1.natAbs) (encodeNat pair.2.natAbs)

theorem polynomialTime_intMultiplication :
    PolynomialTime IntMagnitudeMachine.pairEncoding IntMagnitudeMachine.encoding
      (fun pair : ℤ × ℤ => pair.1 * pair.2) := ⟨intMultiplicationComputableInPolyTime⟩

end ImpDichotomy.Complexity

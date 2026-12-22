import ImpDichotomy.Complexity.MachineList
import ImpDichotomy.Complexity.Codec

/-!
# A binary successor machine

The input and output words have least significant bits first, as in the
project's binary natural encoding. A finite carry state scans every input
symbol and a temporary stack restores the output order. No unbounded natural
number is stored in the finite control.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace IncrementMachine

def increment : Bits → Bits
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: increment rest

def withCarry (carry : Bool) (input : Bits) : Bits :=
  if carry then increment input else input

@[simp]
theorem withCarry_nil (carry : Bool) : withCarry carry [] = if carry then [true] else [] := rfl

theorem withCarry_cons (carry b : Bool) (rest : Bits) :
    withCarry carry (b :: rest) =
      (if carry then !b else b) :: withCarry (carry && b) rest := by
  cases carry <;> cases b <;> rfl

theorem increment_length_le (input : Bits) : (increment input).length ≤ input.length + 1 := by
  induction input with
  | nil => simp [increment]
  | cons b rest ih =>
    cases b with
    | false => simp [increment]
    | true => simpa [increment] using Nat.add_le_add_right ih 1

theorem withCarry_length_le (carry : Bool) (input : Bits) :
    (withCarry carry input).length ≤ input.length + 1 := by
  cases carry
  · simp [withCarry]
  · exact increment_length_le input

theorem increment_encodePosNum (n : PosNum) :
    increment (encodePosNum n) = encodePosNum n.succ := by
  induction n with
  | one => rfl
  | bit0 n ih => rfl
  | bit1 n ih => simpa [encodePosNum, increment, PosNum.succ] using congrArg (List.cons false) ih

theorem increment_encodeNum (n : Num) :
    increment (encodeNum n) = encodeNum n.succ := by
  cases n with
  | zero => rfl
  | pos n => exact increment_encodePosNum n

theorem increment_encodeNat (n : ℕ) : increment (encodeNat n) = encodeNat (n + 1) := by
  change increment (encodeNum (n : Num)) = encodeNum ((n + 1 : ℕ) : Num)
  rw [increment_encodeNum]
  congr 1
  apply Num.to_nat_inj.mp
  simp [Num.succ_to_nat]

inductive Stack
  | input
  | temporary
  | output
  deriving DecidableEq, Fintype

inductive Label
  | scan
  | reverse
  deriving DecidableEq, Fintype

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label
  main := .scan
  σ := Bool × Option Bool
  initialState := (true, none)
  m
    | .scan => .pop .input (fun state head => (state.1, head))
        (.branch (fun state => state.2.isSome)
          (.push .temporary
            (fun state => if state.1 then !(state.2.getD false) else state.2.getD false)
            (.load (fun state => (state.1 && state.2.getD false, none))
              (.goto (fun _ => .scan))))
          (.branch Prod.fst
            (.push .temporary (fun _ => true)
              (.load (fun _ => (true, none)) (.goto (fun _ => .reverse))))
            (.load (fun _ => (true, none)) (.goto (fun _ => .reverse)))))
    | .reverse => .pop .temporary (fun _ head => (true, head))
        (.branch (fun state => state.2.isSome)
          (.push .output (fun state => state.2.getD false)
            (.load (fun _ => (true, none)) (.goto (fun _ => .reverse))))
          (.load (fun _ => (true, none)) .halt))

def cfg (label : Label) (carry : Bool) (input temporary output : Bits) : computer.Cfg where
  l := some label
  var := (carry, none)
  stk
    | .input => input
    | .temporary => temporary
    | .output => output

theorem init_eq_cfg (input : Bits) : initList computer input = cfg .scan true input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step (carry b : Bool) (input temporary output : Bits) :
    computer.step (cfg .scan carry (b :: input) temporary output) =
      some (cfg .scan (carry && b) input ((if carry then !b else b) :: temporary) output) := by
  cases carry <;> cases b <;>
    (apply congrArg some; apply MachineEmbedding.cfg_ext
     · rfl
     · rfl
     · funext k; cases k <;> rfl)

theorem scan_nil_step (carry : Bool) (temporary output : Bits) :
    computer.step (cfg .scan carry [] temporary output) =
      some (cfg .reverse true [] ((withCarry carry []).reverse ++ temporary) output) := by
  cases carry <;>
    (apply congrArg some; apply MachineEmbedding.cfg_ext
     · rfl
     · rfl
     · funext k; cases k <;> rfl)

theorem reverse_cons_step (b : Bool) (temporary output : Bits) :
    computer.step (cfg .reverse true [] (b :: temporary) output) =
      some (cfg .reverse true [] temporary (b :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_nil_step (output : Bits) :
    computer.step (cfg .reverse true [] [] output) = some (haltList computer output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def scan_run (carry : Bool) (input temporary output : Bits) :
    EvalsToInTime computer.step (cfg .scan carry input temporary output)
      (some (cfg .reverse true [] ((withCarry carry input).reverse ++ temporary) output))
      (input.length + 1) := by
  induction input generalizing carry temporary with
  | nil => exact ⟨⟨1, scan_nil_step carry temporary output⟩, le_refl _⟩
  | cons b input ih =>
    let htail := ih (carry && b) ((if carry then !b else b) :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      scan_cons_step, withCarry_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def reverse_run (temporary output : Bits) :
    EvalsToInTime computer.step (cfg .reverse true [] temporary output)
      (some (haltList computer (temporary.reverse ++ output))) (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, reverse_nil_step output⟩, le_refl _⟩
  | cons b temporary ih =>
    let htail := ih (b :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def computer_outputs (input : Bits) :
    TM2OutputsInTime computer input (some (increment input)) (2 * input.length + 3) := by
  have hscan : EvalsToInTime computer.step (initList computer input)
      (some (cfg .reverse true [] (increment input).reverse [])) (input.length + 1) := by
    simpa [init_eq_cfg, withCarry] using scan_run true input [] []
  have hreverse : EvalsToInTime computer.step
      (cfg .reverse true [] (increment input).reverse [])
      (some (haltList computer (increment input))) ((increment input).length + 1) := by
    simpa using reverse_run (increment input).reverse []
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hscan hreverse
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hlen := increment_length_le input
  omega

end IncrementMachine

noncomputable def incrementBitsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding IncrementMachine.increment where
  tm := IncrementMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 3
  outputsFun input := by
    change TM2OutputsInTime IncrementMachine.computer (input.map id)
      (some ((IncrementMachine.increment input).map id)) ((2 * Polynomial.X + 3).eval input.length)
    simpa using IncrementMachine.computer_outputs input

/-- Successor is polynomial in the actual binary encoding length. -/
noncomputable def natSuccessorComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool finEncodingNatBool Nat.succ where
  tm := IncrementMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 3
  outputsFun n := by
    change TM2OutputsInTime IncrementMachine.computer ((encodeNat n).map id)
      (some ((encodeNat (n + 1)).map id)) ((2 * Polynomial.X + 3).eval (encodeNat n).length)
    simpa [IncrementMachine.increment_encodeNat] using
      IncrementMachine.computer_outputs (encodeNat n)

theorem polynomialTime_natSuccessor :
    PolynomialTime finEncodingNatBool finEncodingNatBool Nat.succ :=
  ⟨natSuccessorComputableInPolyTime⟩

end ImpDichotomy.Complexity

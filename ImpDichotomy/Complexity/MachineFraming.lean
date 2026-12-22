import ImpDichotomy.Complexity.MachineList
import ImpDichotomy.Complexity.Codec

/-!
# An actual TM2 machine for the prefix bit framing code

The scan writes `true` followed by each payload bit to a reversed temporary
stack, then writes the final `false`. A second phase reverses the temporary
stack onto the output and empties both work stacks. The bound is `3n+3` steps.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition ListMachine

namespace FramingMachine

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet Bool Bool
  Λ := Label
  main := .scan
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | .scan => .pop .input (fun _ head => head)
        (.branch Option.isSome
          (.push .temporary (fun _ => true)
            (.push .temporary (fun state => state.getD false)
              (.load (fun _ => none) (.goto (fun _ => .scan)))))
          (.push .temporary (fun _ => false)
            (.load (fun _ => none) (.goto (fun _ => .reverse)))))
    | .reverse => .pop .temporary (fun _ head => head)
        (.branch Option.isSome
          (.push .output (fun state => state.getD false)
            (.load (fun _ => none) (.goto (fun _ => .reverse))))
          (.load (fun _ => none) .halt))

def cfg (label : Label) (input temporary output : Bits) : computer.Cfg :=
  ListMachine.cfg (id : Bool → Bool) false label input temporary output

theorem init_eq_cfg (input : Bits) : initList computer input = cfg .scan input [] [] :=
  ListMachine.init_eq_cfg (id : Bool → Bool) false input

theorem scan_cons_step (b : Bool) (input temporary output : Bits) :
    computer.step (cfg .scan (b :: input) temporary output) =
      some (cfg .scan input (b :: true :: temporary) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_nil_step (temporary output : Bits) :
    computer.step (cfg .scan [] temporary output) =
      some (cfg .reverse [] (false :: temporary) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_cons_step (b : Bool) (temporary output : Bits) :
    computer.step (cfg .reverse [] (b :: temporary) output) =
      some (cfg .reverse [] temporary (b :: output)) :=
  ListMachine.reverse_cons_step (id : Bool → Bool) false b temporary output

theorem reverse_nil_step (output : Bits) :
    computer.step (cfg .reverse [] [] output) = some (haltList computer output) :=
  ListMachine.reverse_nil_step (id : Bool → Bool) false output

def scan_run (input temporary output : Bits) :
    EvalsToInTime computer.step (cfg .scan input temporary output)
      (some (cfg .reverse [] ((PrefixCodec.frameBits input).reverse ++ temporary) output))
      (input.length + 1) := by
  induction input generalizing temporary with
  | nil => exact {
      steps := 1
      evals_in_steps := scan_nil_step temporary output
      steps_le_m := le_refl _
    }
  | cons b input ih =>
    let htail := ih (b :: true :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      scan_cons_step, PrefixCodec.frameBits, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def reverse_run (temporary output : Bits) :
    EvalsToInTime computer.step (cfg .reverse [] temporary output)
      (some (haltList computer (temporary.reverse ++ output)))
      (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact {
      steps := 1
      evals_in_steps := reverse_nil_step output
      steps_le_m := le_refl _
    }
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
    TM2OutputsInTime computer input (some (PrefixCodec.frameBits input))
      (3 * input.length + 3) := by
  have hf : EvalsToInTime computer.step (initList computer input)
      (some (cfg .reverse [] (PrefixCodec.frameBits input).reverse []))
      (input.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using scan_run input [] []
  have hs : EvalsToInTime computer.step
      (cfg .reverse [] (PrefixCodec.frameBits input).reverse [])
      (some (haltList computer (PrefixCodec.frameBits input))) (2 * input.length + 2) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse,
      PrefixCodec.frameBits_length, Nat.add_assoc] using
      reverse_run (PrefixCodec.frameBits input).reverse []
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hf hs
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  omega

end FramingMachine

noncomputable def frameBitsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding PrefixCodec.frameBits where
  tm := FramingMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3 * Polynomial.X + 3
  outputsFun input := by
    change TM2OutputsInTime FramingMachine.computer (input.map id)
      (some ((PrefixCodec.frameBits input).map id)) ((3 * Polynomial.X + 3).eval input.length)
    simpa using FramingMachine.computer_outputs input

theorem polynomialTime_frameBits : PolynomialTime bitsEncoding bitsEncoding PrefixCodec.frameBits :=
  ⟨frameBitsComputableInPolyTime⟩

end ImpDichotomy.Complexity

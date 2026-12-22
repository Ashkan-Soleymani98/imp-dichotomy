import ImpDichotomy.Complexity.MachineFiniteAutomaton
import ImpDichotomy.Complexity.MachineListIndexEncoding

/-! # Retaining optional parse success on an actual finite machine

Only the first tag determines the Boolean result. The machine still scans
and consumes the entire encoded value, then resets control and emits one
Boolean in at most input.length+1 steps. In particular, failure remains
distinct from a successful empty list value.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace OptionSomeMachine

def automaton {G : Type} : FiniteAutomaton (FiniteFilterMachine.Symbol G) Bool (Option Bool) where
  start := none
  step state token := match state with
    | some bit => some bit
    | none => some (match token with | .success => true | _ => false)
  finish state := state.getD false

theorem fold_some {G : Type} (word : List (FiniteFilterMachine.Symbol G)) (bit : Bool) :
    word.foldl automaton.step (some bit) = some bit := by
  induction word with
  | nil => rfl
  | cons head word ih => exact ih

theorem run_encode {A : Type} (ea : FinEncoding A) (result : Option A) :
    automaton.run (ListIndexMachine.encodeOption ea result) = result.isSome := by
  cases result with
  | none => rfl
  | some a =>
    change (((ea.encode a).map FiniteFilterMachine.Symbol.letter).foldl automaton.step (some true)).getD false = true
    rw [fold_some]
    rfl

noncomputable def computableInPolyTime {A : Type} (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding ea) finEncodingBoolBool Option.isSome := by
  letI := ea.ΓFin
  exact {
    tm := FiniteAutomatonMachine.computer automaton
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun result := by
      have h := FiniteAutomatonMachine.computer_outputs automaton (ListIndexMachine.encodeOption ea result)
      change TM2OutputsInTime (FiniteAutomatonMachine.computer automaton)
        ((ListIndexMachine.encodeOption ea result).map id) (some ([result.isSome].map id)) _
      simpa only [List.map_id, run_encode, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h
  }

end OptionSomeMachine

noncomputable def optionIsSomeComputableInPolyTime {A : Type} (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding ea) finEncodingBoolBool Option.isSome :=
  OptionSomeMachine.computableInPolyTime ea

noncomputable def optionIsSomeComputable {A : Type} (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding ea) finEncodingBoolBool Option.isSome :=
  OptionSomeMachine.computableInPolyTime ea

end ImpDichotomy.Complexity

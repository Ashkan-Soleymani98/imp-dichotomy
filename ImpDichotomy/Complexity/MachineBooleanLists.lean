import ImpDichotomy.Complexity.MachineFiniteWordLanguage
import ImpDichotomy.Complexity.MachineFoldEncoding

/-!
# Actual Boolean conjunction and list conjunction machines

These scans use ordinary Boolean output encodings. The list scanner retains
only a Boolean accumulator, consumes both item and separator symbols and
returns true on the empty list.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace BooleanListMachine

def automaton : FiniteAutomaton (FoldMachine.ListSymbol Bool) Bool Bool where
  start := true
  step state token := match token with
    | .data bit => state && bit
    | .separator => state
  finish := id

theorem fold_encode (values : List Bool) (state : Bool) :
    (FoldMachine.encodeList finEncodingBoolBool values).foldl automaton.step state = (state && values.all id) := by
  induction values generalizing state with
  | nil => simp [FoldMachine.encodeList_nil]
  | cons bit values ih =>
    change (FoldMachine.encodeList finEncodingBoolBool values).foldl automaton.step (state && bit) =
      (state && (bit && values.all id))
    rw [ih, Bool.and_assoc]

theorem run_encode (values : List Bool) :
    automaton.run (FoldMachine.encodeList finEncodingBoolBool values) = values.all id := by
  simpa only [FiniteAutomaton.run, automaton, id_eq, Bool.true_and] using fold_encode values true

noncomputable def allComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding finEncodingBoolBool) finEncodingBoolBool
      (fun values => values.all id) where
  tm := FiniteAutomatonMachine.computer automaton
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun values := by
    have h := FiniteAutomatonMachine.computer_outputs automaton (FoldMachine.encodeList finEncodingBoolBool values)
    change TM2OutputsInTime (FiniteAutomatonMachine.computer automaton)
      ((FoldMachine.encodeList finEncodingBoolBool values).map id)
      (some ([values.all id].map id)) ((Polynomial.X + 1 : Polynomial ℕ).eval
        (FoldMachine.encodeList finEncodingBoolBool values).length)
    simpa only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      run_encode] using h

noncomputable def andComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool) finEncodingBoolBool
      (fun pair => pair.1 && pair.2) := by
  letI : DecidableEq (ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool).Γ :=
    inferInstanceAs (DecidableEq (ProductMachine.Symbol Bool Bool))
  let accepted := [ProductMachine.encode [true] [true]]
  have h := FiniteWordLanguageMachine.computableInPolyTime accepted
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun pair := by
      have hp : decide ((ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool).encode pair ∈ accepted) =
          (pair.1 && pair.2) := by
        rcases pair with ⟨left, right⟩
        cases left <;> cases right <;> rfl
      simpa only [listEncoding, id_eq, hp] using
        h.outputsFun ((ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool).encode pair)
  }

end BooleanListMachine

end ImpDichotomy.Complexity

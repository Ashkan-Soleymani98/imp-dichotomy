import ImpDichotomy.Complexity.MachinePinSearch
import ImpDichotomy.Complexity.MachinePinLookup

/-! # Actual guarded witness extraction and assignment-array output

An initial oracle test distinguishes infeasibility even for zero variables.
After bounded pinning, dynamic pin lookup writes a value for every explicit
variable index. Only a Boolean flag denotes failure; payload data remain on
stacks and the array always has the declared index-list length.
-/

namespace ImpDichotomy.Complexity.WitnessSearchMachine

open Turing Computability MachineComposition Algorithm
open PinSearchMachine

variable {D Q : Type} [Fintype D]

def inputEncoding (eq : FinEncoding Q) : FinEncoding (List ℕ × Q) :=
  ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) eq

def value (default : D) (pair : ℕ × Pins D) : D := (pair.2.lookup pair.1).getD default

noncomputable def valueComputableInPolyTime (default : D) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool NumberedPinMachine.pinsEncoding)
      (singletonEncoding D) (value default) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (NumberedPinMachine.pinsEncoding (D := D))
  have hp := productSecondTotalComputableInPolyTime finEncodingNatBool (NumberedPinMachine.pinsEncoding (D := D))
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hx)
    PinLookupMachine.computableInPolyTime
  exact MachineComposition.comp hlookup (finiteInputFunctionComputableInPolyTime (singletonEncoding D) default
    (fun answer : Option D => answer.getD default))

def values (default : D) (pair : List ℕ × Pins D) : List D := pair.1.map (fun x => value default (x, pair.2))

noncomputable def valuesComputableInPolyTime (default : D) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) NumberedPinMachine.pinsEncoding)
      (FoldMachine.listEncoding (singletonEncoding D)) (values default) :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding D) NumberedPinMachine.pinsEncoding
    (value default) (valueComputableInPolyTime default)

def guardedPins (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (pair : List ℕ × Q) : State D Q :=
  if oracle ([], pair.2) then search alphabet default oracle (pair.1, ([], pair.2)) else (false, [], pair.2)

noncomputable def guardedPinsComputableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding eq) (stateEncoding (D := D) eq) (guardedPins alphabet default oracle) := by
  let ev := FoldMachine.listEncoding finEncodingNatBool
  let ei := inputEncoding eq
  have hv := productFirstTotalComputableInPolyTime ev eq
  have hq := productSecondTotalComputableInPolyTime ev eq
  have hempty := constantEncodedComputableInPolyTime ei NumberedPinMachine.pinsEncoding ([] : Pins D)
  have hc := fanoutComputableInPolyTime ProductMachine.Symbol.separator hempty hq
  have htest := MachineComposition.comp hc htime
  have hrun := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hc)
    (PinSearchMachine.computableInPolyTime eq alphabet default oracle htime)
  have hf := constantEncodedComputableInPolyTime ei finEncodingBoolBool false
  have hfail := fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hc
  exact ConditionalMachine.branchComputableInPolyTime ei (stateEncoding eq) ProductMachine.Symbol.separator htest hrun hfail

def outputEncoding : FinEncoding (Bool × List D) :=
  ProductMachine.encoding finEncodingBoolBool (FoldMachine.listEncoding (singletonEncoding D))

def run (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (pair : List ℕ × Q) : Bool × List D :=
  let out := guardedPins alphabet default oracle pair
  (out.1, values default (pair.1, out.2.1))

noncomputable def computableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding eq) (outputEncoding (D := D)) (run alphabet default oracle) := by
  let ev := FoldMachine.listEncoding finEncodingNatBool
  let es := stateEncoding (D := D) eq
  have hvars := productFirstTotalComputableInPolyTime ev eq
  have hs := guardedPinsComputableInPolyTime eq alphabet default oracle htime
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (contextEncoding eq))
  have hp := MachineComposition.comp (MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (contextEncoding eq)))
    (productFirstTotalComputableInPolyTime NumberedPinMachine.pinsEncoding eq)
  have hv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hvars hp)
    (valuesComputableInPolyTime default)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hv

omit [Fintype D] in
theorem guardedPins_option (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (vars : List ℕ) (context : Q) :
    resultOption (guardedPins alphabet default oracle (vars, context)) =
      if oracle ([], context) then (pinSearch alphabet (fun pins => oracle (pins, context)) vars []).1 else none := by
  unfold guardedPins
  split
  · exact fold_correct alphabet default oracle vars [] context
  · rfl

omit [Fintype D] in
theorem guardedPins_witness (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (vars : List ℕ) (context : Q) :
    (resultOption (guardedPins alphabet default oracle (vars, context))).map (assignmentOfPins default) =
      (witnessSearch alphabet default vars (fun pins => oracle (pins, context))).1 := by
  rw [guardedPins_option]
  cases h : oracle ([], context) <;> simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none, witnessSearch]

omit [Fintype D] in
theorem run_length (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (input : List ℕ × Q) :
    (run alphabet default oracle input).2.length = input.1.length := by
  simp only [run, values, List.length_map]

omit [Fintype D] in
theorem run_values (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (vars : List ℕ) (context : Q) :
    (run alphabet default oracle (vars, context)).2 =
      vars.map (assignmentOfPins default (guardedPins alphabet default oracle (vars, context)).2.1) := rfl

end ImpDichotomy.Complexity.WitnessSearchMachine

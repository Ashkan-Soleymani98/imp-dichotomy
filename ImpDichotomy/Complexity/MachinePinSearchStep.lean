import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.Complexity.MachinePinnedRowQuery

/-! # Actual finite-alphabet variable-pinning search step

The variable number, current pins and arbitrary oracle context remain encoded
on stacks. Only candidate values come from the fixed finite domain. Boolean
oracle answers are paired with those values before first-match scanning, so
no unbounded context is hidden in the finite search control.
-/

namespace ImpDichotomy.Complexity.PinSearchMachine

open Turing Computability MachineComposition Algorithm

variable {D Q : Type} [Fintype D]

abbrev Pins (D : Type) := List (ℕ × D)
abbrev Context (D Q : Type) := Pins D × Q
abbrev ChoiceInput (D Q : Type) := ℕ × Context D Q
abbrev State (D Q : Type) := Bool × Context D Q

def contextEncoding (eq : FinEncoding Q) : FinEncoding (Context D Q) :=
  ProductMachine.encoding NumberedPinMachine.pinsEncoding eq

def choiceEncoding (eq : FinEncoding Q) : FinEncoding (ChoiceInput D Q) :=
  ProductMachine.encoding finEncodingNatBool (contextEncoding eq)

def answerEncoding : FinEncoding (Bool × D) := ProductMachine.encoding finEncodingBoolBool (singletonEncoding D)
def stateEncoding (eq : FinEncoding Q) : FinEncoding (State D Q) := ProductMachine.encoding finEncodingBoolBool (contextEncoding eq)

def testValue (oracle : Pins D × Q → Bool) (pair : D × ChoiceInput D Q) : Bool × D :=
  (oracle ((pair.2.1, pair.1) :: pair.2.2.1, pair.2.2.2), pair.1)

noncomputable def testValueComputableInPolyTime (eq : FinEncoding Q) (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding D) (choiceEncoding eq))
      (answerEncoding (D := D)) (testValue oracle) := by
  let ed := singletonEncoding D
  let ec := choiceEncoding (D := D) eq
  have ha := productFirstTotalComputableInPolyTime ed ec
  have hc := productSecondTotalComputableInPolyTime ed ec
  have hx := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding eq))
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding eq))
  have hp := MachineComposition.comp hs (productFirstTotalComputableInPolyTime NumberedPinMachine.pinsEncoding eq)
  have hq := MachineComposition.comp hs (productSecondTotalComputableInPolyTime NumberedPinMachine.pinsEncoding eq)
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hx ha
  have hone := MachineComposition.comp hpair (FoldMachine.singletonComputableInPolyTime NumberedPinMachine.pinEncoding)
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone hp)
    (FoldMachine.appendComputableInPolyTime NumberedPinMachine.pinEncoding)
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hq) htime
  simpa only [Function.comp_def, testValue, List.singleton_append] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator htest ha

def choose (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (input : ChoiceInput D Q) : Bool × D :=
  let answer := FindFirstMachine.select Prod.fst (false, default)
    (alphabet.map (fun a => testValue oracle (a, input)))
  (answer.1, answer.2.2)

noncomputable def chooseComputableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (choiceEncoding (D := D) eq) (answerEncoding (D := D)) (choose alphabet default oracle) := by
  let ea := answerEncoding (D := D)
  let ec := choiceEncoding (D := D) eq
  have hletters := constantEncodedComputableInPolyTime ec (FoldMachine.listEncoding (singletonEncoding D)) alphabet
  have hctx := idComputableInPolyTime ec
  have htests := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hletters hctx)
    (encodedListMapWithContextComputableInPolyTime (singletonEncoding D) ea ec (testValue oracle)
      (testValueComputableInPolyTime eq oracle htime))
  have hscan := MachineComposition.comp htests (FindFirstMachine.computableInPolyTime ea (false, default) Prod.fst
    (productFirstTotalComputableInPolyTime finEncodingBoolBool (singletonEncoding D)))
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool ea
  have ha := MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingBoolBool ea)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (singletonEncoding D))
  simpa only [Function.comp_def, choose] using MachineComposition.comp hscan
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf ha)

omit [Fintype D] in
theorem choose_firstSupported (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (input : ChoiceInput D Q) :
    choose alphabet default oracle input =
      match (firstSupported (fun a => oracle ((input.1, a) :: input.2.1, input.2.2)) alphabet).1 with
      | none => (false, default)
      | some a => (true, a) := by
  induction alphabet with
  | nil => rfl
  | cons a rest ih =>
    cases ht : oracle ((input.1, a) :: input.2.1, input.2.2) <;>
      simp only [choose, List.map_cons, testValue, FindFirstMachine.select, firstSupported, ht,
        Bool.false_eq_true, ↓reduceIte] at *
    · exact ih

def update (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (pair : ℕ × Context D Q) : State D Q :=
  let answer := choose alphabet default oracle pair
  (answer.1, ((pair.1, answer.2) :: pair.2.1, pair.2.2))

noncomputable def updateComputableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (choiceEncoding (D := D) eq) (stateEncoding (D := D) eq) (update alphabet default oracle) := by
  let ec := contextEncoding (D := D) eq
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool ec
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool ec
  have hp := MachineComposition.comp hc (productFirstTotalComputableInPolyTime NumberedPinMachine.pinsEncoding eq)
  have hq := MachineComposition.comp hc (productSecondTotalComputableInPolyTime NumberedPinMachine.pinsEncoding eq)
  have ha := chooseComputableInPolyTime eq alphabet default oracle htime
  have hf := MachineComposition.comp ha (productFirstTotalComputableInPolyTime finEncodingBoolBool (singletonEncoding D))
  have hv := MachineComposition.comp ha (productSecondTotalComputableInPolyTime finEncodingBoolBool (singletonEncoding D))
  have hpin := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hv)
    (FoldMachine.singletonComputableInPolyTime NumberedPinMachine.pinEncoding)
  have hpins := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpin hp)
    (FoldMachine.appendComputableInPolyTime NumberedPinMachine.pinEncoding)
  simpa only [Function.comp_def, update, List.singleton_append] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpins hq)

def step (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (pair : ℕ × State D Q) : State D Q :=
  if pair.2.1 then update alphabet default oracle (pair.1, pair.2.2) else pair.2

noncomputable def stepComputableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (stateEncoding (D := D) eq))
      (stateEncoding (D := D) eq) (step alphabet default oracle) := by
  let es := stateEncoding (D := D) eq
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool es
  have hs := productSecondTotalComputableInPolyTime finEncodingNatBool es
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (contextEncoding eq))
  have hc := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool (contextEncoding eq))
  have hu := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hc)
    (updateComputableInPolyTime eq alphabet default oracle htime)
  exact ConditionalMachine.branchComputableInPolyTime _ es ProductMachine.Symbol.separator hf hu hs

end ImpDichotomy.Complexity.PinSearchMachine

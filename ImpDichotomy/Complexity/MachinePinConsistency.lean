import ImpDichotomy.Complexity.MachinePinLookup
import ImpDichotomy.Complexity.MachineFinitePredicate

/-! # Actual polynomial-time detection of conflicting pins -/

namespace ImpDichotomy.Complexity.PinConsistencyMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

def checkPin (pair : (ℕ × D) × List (ℕ × D)) : Bool :=
  decide (pair.2.lookup pair.1.1 = some pair.1.2)

def check (pins : List (ℕ × D)) : Bool := pins.all (fun pin => checkPin (pin, pins))

theorem check_eq_true_iff (pins : List (ℕ × D)) :
    check pins = true ↔ Reduction.PinListConsistent pins := by
  simp only [check, List.all_eq_true, checkPin, decide_eq_true_eq]
  constructor
  · intro h x a b ha hb
    exact Option.some.inj ((h (x, a) ha).symm.trans (h (x, b) hb))
  · intro h pin hp
    exact Reduction.pinMapOfList_eq_some_of_mem pins h pin.1 pin.2 hp

noncomputable def checkPinComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (NumberedPinMachine.pinEncoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)))
      finEncodingBoolBool checkPin := by
  let eP := NumberedPinMachine.pinEncoding (D := D)
  let eL := NumberedPinMachine.pinsEncoding (D := D)
  have hp := productFirstTotalComputableInPolyTime eP eL
  have hl := productSecondTotalComputableInPolyTime eP eL
  have hx := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hv := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have ho := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hx)
    PinLookupMachine.computableInPolyTime
  have heq := FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding (PinLookupMachine.optionEncoding (D := D)) (singletonEncoding D))
    (fun pair : Option D × D => decide (pair.1 = some pair.2))
  simpa only [Function.comp_def, checkPin] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hv) heq

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (NumberedPinMachine.pinsEncoding (D := D)) finEncodingBoolBool check := by
  let eL := NumberedPinMachine.pinsEncoding (D := D)
  have hid := Turing.idComputableInPolyTime eL
  have hm := encodedListMapWithContextComputableInPolyTime NumberedPinMachine.pinEncoding finEncodingBoolBool
    eL checkPin checkPinComputableInPolyTime
  have hb := MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hid hid) hm
  simpa only [Function.comp_def, check, List.all_map, id_eq] using
    MachineComposition.comp hb BooleanListMachine.allComputableInPolyTime

end ImpDichotomy.Complexity.PinConsistencyMachine

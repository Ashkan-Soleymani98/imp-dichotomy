import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineNumberedPins
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Reduction.PinLists

/-!
# First-match lookup of input-sized pin lists

The variable number stays on a stack. The only additional accumulator value
is an optional element of the fixed finite domain. Actual prefix state sizes
never exceed the initial state size, independently of the numeric key and of
the pin list. This discharges the fold compiler's size obligation.
-/

namespace ImpDichotomy.Complexity.PinLookupMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D]

def optionEncoding : FinEncoding (Option D) := singletonEncoding (Option D)
def stateEncoding : FinEncoding (ℕ × Option D) := ProductMachine.encoding finEncodingNatBool optionEncoding
def stepEncoding : FinEncoding ((ℕ × D) × (ℕ × Option D)) :=
  ProductMachine.encoding NumberedPinMachine.pinEncoding stateEncoding

def step (pair : (ℕ × D) × (ℕ × Option D)) : ℕ × Option D :=
  (pair.2.1, if pair.2.2.isNone && decide (pair.1.1 = pair.2.1) then some pair.1.2 else pair.2.2)

theorem fold_index (pins : List (ℕ × D)) (state : ℕ × Option D) :
    (FoldMachine.fold step pins state).1 = state.1 := by
  induction pins generalizing state with
  | nil => rfl
  | cons pin pins ih => simpa only [FoldMachine.fold_cons, step] using ih (step (pin, state))

theorem fold_some (pins : List (ℕ × D)) (index : ℕ) (a : D) :
    FoldMachine.fold step pins (index, some a) = (index, some a) := by
  induction pins with
  | nil => rfl
  | cons pin pins ih => simpa only [FoldMachine.fold_cons, step, Option.isNone_some,
      Bool.false_and, Bool.false_eq_true, if_false] using ih

theorem fold_none (pins : List (ℕ × D)) (index : ℕ) :
    FoldMachine.fold step pins (index, none) = (index, pins.lookup index) := by
  induction pins with
  | nil => rfl
  | cons pin pins ih =>
    rcases pin with ⟨key, value⟩
    rw [FoldMachine.fold_cons]
    by_cases h : key = index
    · simp only [step, Option.isNone_none, Bool.true_and, h, decide_true, if_true]
      rw [fold_some]
      simp [List.lookup_cons, h]
    · simp only [step, Option.isNone_none, Bool.true_and, h, decide_false, Bool.false_eq_true, if_false]
      rw [ih]
      simp [List.lookup_cons, show (index == key) = false from beq_eq_false_iff_ne.mpr (Ne.symm h)]

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (stepEncoding (D := D)) (stateEncoding (D := D)) step := by
  let eP := NumberedPinMachine.pinEncoding (D := D)
  let eO := optionEncoding (D := D)
  let eS := stateEncoding (D := D)
  let eIn := stepEncoding (D := D)
  have hp := productFirstTotalComputableInPolyTime eP eS
  have hs := productSecondTotalComputableInPolyTime eP eS
  have hx := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingNatBool eO)
  have ho := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingNatBool eO)
  have hk := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hv := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hnone := MachineComposition.comp ho
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (Option.isNone : Option D → Bool))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hk hx)
    natEqualityComputableInPolyTime
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnone heq)
    BooleanListMachine.andComputableInPolyTime
  have hsome := MachineComposition.comp hv
    (finiteInputFunctionComputableInPolyTime eO none (some : D → Option D))
  have hout := ConditionalMachine.branchComputableInPolyTime eIn eO .separator htest hsome ho
  simpa only [Function.comp_def, step] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hout

theorem prefixSizeBound : FoldMachine.PrefixSizeBound (NumberedPinMachine.pinEncoding (D := D))
    (stateEncoding (D := D)) step Polynomial.X := by
  intro pins state before after _
  have hlen : ((stateEncoding (D := D)).encode (FoldMachine.fold step before state)).length =
      ((stateEncoding (D := D)).encode state).length := by
    simp only [stateEncoding, ProductMachine.encoding_length]
    change (finEncodingNatBool.encode (FoldMachine.fold step before state).1).length + 1 + 1 =
      (finEncodingNatBool.encode state.1).length + 1 + 1
    rw [fold_index]
  rw [hlen, Polynomial.eval_X, FoldMachine.inputEncoding, ProductMachine.encoding_length]
  dsimp only
  omega

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) finEncodingNatBool)
      (optionEncoding (D := D)) (fun pair : List (ℕ × D) × ℕ => pair.1.lookup pair.2) := by
  let eL := NumberedPinMachine.pinsEncoding (D := D)
  let eO := optionEncoding (D := D)
  let eS := stateEncoding (D := D)
  let eIn := ProductMachine.encoding eL finEncodingNatBool
  have hl := productFirstTotalComputableInPolyTime eL finEncodingNatBool
  have hx := productSecondTotalComputableInPolyTime eL finEncodingNatBool
  have hn := constantEncodedComputableInPolyTime eIn eO none
  have hstart := fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hn
  have hf := foldComputableInPolyTime NumberedPinMachine.pinEncoding eS step stepComputableInPolyTime
    Polynomial.X prefixSizeBound
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hstart) hf
  simpa only [Function.comp_def, fold_none] using MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime finEncodingNatBool eO)

end ImpDichotomy.Complexity.PinLookupMachine

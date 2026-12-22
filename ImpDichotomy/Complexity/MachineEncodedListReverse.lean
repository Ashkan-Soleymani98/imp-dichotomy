import ImpDichotomy.Complexity.MachineAssignedPolynomial
import ImpDichotomy.Complexity.MachineListMapContext

/-! # Actual reversal of a delimited list of arbitrary encoded elements -/

namespace ImpDichotomy.Complexity.EncodedListReverseMachine

open Turing Computability MachineComposition

variable {A : Type}

def step (pair : A × List A) : List A := pair.1 :: pair.2

theorem fold_step (xs initial : List A) : FoldMachine.fold step xs initial = xs.reverse ++ initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a xs ih =>
    simp only [FoldMachine.fold_cons, step, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem encodeList_reverse_length (ea : FinEncoding A) (xs : List A) :
    (FoldMachine.encodeList ea xs.reverse).length = (FoldMachine.encodeList ea xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.reverse_cons, FoldMachine.encodeList_append, FoldMachine.encodeList_cons,
      FoldMachine.encodeList_nil, List.length_append, List.length_map, List.length_cons, List.length_nil, ih]
    omega

noncomputable def stepComputableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (FoldMachine.listEncoding ea))
      (FoldMachine.listEncoding ea) step := by
  have ha := MachineComposition.comp (productFirstTotalComputableInPolyTime ea (FoldMachine.listEncoding ea))
    (FoldMachine.singletonComputableInPolyTime ea)
  have hs := productSecondTotalComputableInPolyTime ea (FoldMachine.listEncoding ea)
  simpa only [Function.comp_def, step, List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hs) (FoldMachine.appendComputableInPolyTime ea)

theorem prefixSizeBound (ea : FinEncoding A) :
    FoldMachine.PrefixSizeBound ea (FoldMachine.listEncoding ea) step Polynomial.X := by
  intro xs initial before after hdecomp
  rw [fold_step]
  simp only [FoldMachine.listEncoding, FoldMachine.encodeList_append, List.length_append,
    encodeList_reverse_length, Polynomial.eval_X]
  rw [FoldMachine.inputEncoding, ProductMachine.encoding_length]
  change (FoldMachine.encodeList ea before).length + (FoldMachine.encodeList ea initial).length ≤
    (FoldMachine.encodeList ea xs).length+(FoldMachine.encodeList ea initial).length+1
  rw [hdecomp, FoldMachine.encodeList_append, List.length_append]
  omega

noncomputable def computableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) (FoldMachine.listEncoding ea) List.reverse := by
  have hf := foldComputableInPolyTime ea (FoldMachine.listEncoding ea) step (stepComputableInPolyTime ea)
    Polynomial.X (prefixSizeBound ea)
  have h := foldFromFixedComputableInPolyTime ea (FoldMachine.listEncoding ea) step [] hf
  simpa only [fold_step, List.append_nil] using h

end ImpDichotomy.Complexity.EncodedListReverseMachine

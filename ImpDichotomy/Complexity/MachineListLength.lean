import ImpDichotomy.Complexity.MachineAssignedPolynomial
import ImpDichotomy.Complexity.MachineIncrement
import ImpDichotomy.Complexity.MachineListMapContext

/-!
# Actual binary length counting for encoded lists

The counter is a canonical binary natural on a stack. Each separator-bounded
iteration calls the checked successor machine. Its encoded prefix size grows
by at most one bit per item and is bounded by the actual original encoding.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace ListLengthMachine

def step {A : Type} (pair : A × ℕ) : ℕ := pair.2 + 1

theorem fold_step {A : Type} (xs : List A) (n : ℕ) : FoldMachine.fold step xs n = n + xs.length := by
  induction xs generalizing n with
  | nil => simp only [FoldMachine.fold_nil, List.length_nil, Nat.add_zero]
  | cons a xs ih =>
    change FoldMachine.fold step xs (n + 1) = n + (xs.length + 1)
    rw [ih]
    omega

theorem successor_length (n : ℕ) : (encodeNat (n + 1)).length ≤ (encodeNat n).length + 1 := by
  rw [← IncrementMachine.increment_encodeNat]
  exact IncrementMachine.increment_length_le _

theorem add_length (n m : ℕ) : (encodeNat (n + m)).length ≤ (encodeNat n).length + m := by
  induction m with
  | zero => simp only [Nat.add_zero, le_refl]
  | succ m ih =>
    have h := successor_length (n + m)
    simpa only [Nat.add_succ] using h.trans (Nat.add_le_add_right ih 1)

theorem prefixSizeBound {A : Type} (eA : FinEncoding A) :
    FoldMachine.PrefixSizeBound eA finEncodingNatBool step Polynomial.X := by
  intro xs n before after hdecomp
  have hcount := FoldMachine.length_le_encodeList_length eA before
  have hprefix : (FoldMachine.encodeList eA before).length ≤ (FoldMachine.encodeList eA xs).length := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append]
    omega
  have hlen := add_length n before.length
  rw [FoldMachine.inputEncoding, ProductMachine.encoding_length]
  simp only [fold_step, Polynomial.eval_X]
  change (encodeNat (n + before.length)).length ≤
    (FoldMachine.encodeList eA xs).length + (encodeNat n).length + 1
  omega

noncomputable def computableInPolyTime {A : Type} (eA : FinEncoding A) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding eA) finEncodingNatBool List.length := by
  have hs := MachineComposition.comp (productSecondTotalComputableInPolyTime eA finEncodingNatBool)
    natSuccessorComputableInPolyTime
  have hstep : TM2ComputableInPolyTime (ProductMachine.encoding eA finEncodingNatBool) finEncodingNatBool
      (step (A := A)) := hs
  have hf := foldComputableInPolyTime eA finEncodingNatBool step hstep Polynomial.X (prefixSizeBound eA)
  have h := foldFromFixedComputableInPolyTime eA finEncodingNatBool step 0 hf
  simpa only [fold_step, Nat.zero_add] using h

end ListLengthMachine

end ImpDichotomy.Complexity

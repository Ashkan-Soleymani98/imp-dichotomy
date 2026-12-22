import ImpDichotomy.Complexity.MaintainedImageRoundSizes
import ImpDichotomy.Complexity.MachineMaintainedLinearIteration

set_option maxHeartbeats 0

/-! # Polynomial bounded iteration of the actual two-branch image learner

The reference is fixed throughout. Each round adds a batch bounded by a
polynomial in that reference; the number of rounds is the fixed coordinate
budget per declared name plus one. The runtime proof does not presuppose
rank descent or semantic correctness of the caller's recursive solver.
-/

namespace ImpDichotomy.Complexity.MaintainedImageIterationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Store := MaintainedEquationChartMachine.Input (D := D)
abbrev State := Bool×Store (D := D)
def encoding := ProductMachine.encoding finEncodingBoolBool (MaintainedEquationChartMachine.encoding (D := D))

noncomputable def advance (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (data : Unit×State (D := D)) : State (D := D) :=
  if data.2.1 then
    (MaintainedImageRoundMachine.go w hm R solve data.2.2,MaintainedImageRoundMachine.next w hm R solve data.2.2)
  else data.2

noncomputable def advanceComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) (advance w hm R solve) := by
  let es := MaintainedEquationChartMachine.encoding (D := D)
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (encoding (D := D))
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool es)
  have hstore := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool es)
  have hg := MachineComposition.comp hstore (MaintainedImageRoundMachine.goComputableInPolyTime w hm R solve hsolve)
  have hn := MachineComposition.comp hstore (MaintainedImageRoundMachine.nextComputableInPolyTime w hm R solve hsolve)
  simpa only [advance,Function.comp_def] using ConditionalMachine.branchComputableInPolyTime _ _
    ProductMachine.Symbol.separator hf (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hn) hs

theorem advance_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    (advance w hm R solve (a,state)).2.2=state.2.2 := by
  unfold advance
  split
  · exact MaintainedImageRoundMachine.next_reference w hm R solve state.2
  · rfl

theorem advance_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (a : Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (advance w hm R solve (a,state))).length ≤
      ((encoding (D := D)).encode state).length+
        (MaintainedImageRoundMachine.incrementPolynomial w hm R solve hsolve).eval
          (((ScopedInstanceMachine.encoding (D := D)).encode state.2.2).length) := by
  have h := MaintainedImageRoundMachine.next_encoded_length_le w hm R solve hsolve state.2
  dsimp only [MaintainedImageRoundMachine.encoding] at h
  unfold advance
  split
  · simp only [encoding,ProductMachine.encoding_length]
    change 1+_+1 ≤ 1+_+1+_
    omega
  · change ((encoding (D := D)).encode state).length ≤ ((encoding (D := D)).encode state).length+_
    omega

theorem fold_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    (FoldMachine.fold (advance w hm R solve) xs state).2.2=state.2.2 := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_reference]

theorem fold_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (xs : List Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (FoldMachine.fold (advance w hm R solve) xs state)).length ≤
      ((encoding (D := D)).encode state).length+xs.length*
        (MaintainedImageRoundMachine.incrementPolynomial w hm R solve hsolve).eval
          (((ScopedInstanceMachine.encoding (D := D)).encode state.2.2).length) := by
  induction xs generalizing state with
  | nil => simp only [FoldMachine.fold_nil,List.length_nil,Nat.zero_mul,Nat.add_zero,le_refl]
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    have hi := ih (advance w hm R solve (a,state))
    rw [advance_reference] at hi
    have hs := advance_encoded_length_le w hm R solve hsolve a state
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

noncomputable def prefixPolynomial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) : Polynomial ℕ :=
  Polynomial.X+Polynomial.X*MaintainedImageRoundMachine.incrementPolynomial w hm R solve hsolve

theorem prefixSizeBound (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (encoding (D := D)) (advance w hm R solve)
      (prefixPolynomial w hm R solve hsolve) := by
  intro xs state before after hsplit
  let N := ((FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D))).encode (xs,state)).length
  have hN : N=(FoldMachine.encodeList (singletonEncoding Unit) xs).length+((encoding (D := D)).encode state).length+1 :=
    ProductMachine.encoding_length _ _ _
  have hcount : before.length ≤ N := by
    have hb : before.length ≤ xs.length := by rw [hsplit,List.length_append]; omega
    exact hb.trans ((FoldMachine.length_le_encodeList_length (singletonEncoding Unit) xs).trans (by omega))
  have hstate : ((encoding (D := D)).encode state).length ≤ N := by omega
  have href : ((ScopedInstanceMachine.encoding (D := D)).encode state.2.2).length ≤ N := by
    rw [encoding,ProductMachine.encoding_length,MaintainedEquationChartMachine.encoding,ProductMachine.encoding_length] at hstate
    omega
  have hinc := SerialProgram.natPolynomial_eval_monotone
    (MaintainedImageRoundMachine.incrementPolynomial w hm R solve hsolve) href
  have hmul := Nat.mul_le_mul hcount hinc
  have hfold := fold_encoded_length_le w hm R solve hsolve before state
  simp only [prefixPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
  exact hfold.trans (Nat.add_le_add hstate hmul)

noncomputable def foldComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) (fun data=>FoldMachine.fold (advance w hm R solve) data.1 data.2) :=
  Complexity.foldComputableInPolyTime (singletonEncoding Unit) (encoding (D := D)) (advance w hm R solve)
    (advanceComputableInPolyTime w hm R solve hsolve) (prefixPolynomial w hm R solve hsolve)
    (prefixSizeBound w hm R solve hsolve)

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : State (D := D) :=
  FoldMachine.fold (advance w hm R solve) (MaintainedLinearIterationMachine.fuel w hm store) (true,store)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) (encoding (D := D)) (run w hm R solve) :=
  MachineComposition.comp (MaintainedLinearIterationMachine.setupComputableInPolyTime w hm)
    (foldComputableInPolyTime w hm R solve hsolve)

end ImpDichotomy.Complexity.MaintainedImageIterationMachine

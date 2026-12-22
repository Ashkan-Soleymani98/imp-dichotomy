import ImpDichotomy.Complexity.MaintainedSparseCutSizes

/-!
# Actual polynomially bounded maintained linear learning iteration

Continuation requires old feasibility, failed full coverage, a selected
nonzero cut, and new feasibility. All other outcomes freeze the old store;
the final round can be inspected to distinguish them. This module compiles
the iteration and proves retained-size bounds, without identifying absence
of an eligible cut with unsatisfiability.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearIterationMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Store := MaintainedEquationChartMachine.Input (D := D)
abbrev State := Bool×Store (D := D)
def encoding := ProductMachine.encoding finEncodingBoolBool (MaintainedEquationChartMachine.encoding (D := D))

noncomputable def go (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Bool :=
  (MaintainedEquationChartMachine.run w hm store).1 && !MaintainedLinearRoundMachine.full w hm solve store &&
    (MaintainedLinearRoundMachine.mixed w hm R solve store).2.1 &&
    (MaintainedLinearRoundMachine.mixed w hm R solve store).2.2.2.1

noncomputable def goComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) finEncodingBoolBool (go w hm R solve) := by
  let em := MaintainedMixedStepMachine.resultEncoding (D := D)
  let es := MaintainedEquationChartMachine.encoding (D := D)
  let eg := MaintainedEquationChartMachine.resultEncoding
  have hg := MachineComposition.comp (MaintainedEquationChartMachine.computableInPolyTime w hm)
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  have hf := MachineComposition.comp (MaintainedLinearRoundMachine.fullComputableInPolyTime w hm solve hsolve) booleanNotComputableInPolyTime
  have hgf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hf) BooleanListMachine.andComputableInPolyTime
  have hmix := MaintainedLinearRoundMachine.mixedComputableInPolyTime w hm R solve hsolve
  have ht := MachineComposition.comp hmix (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding es eg)))
  have hsel := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding es eg))
  have hnext := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding es eg))
  have hnew := MachineComposition.comp (MachineComposition.comp hnext (productSecondTotalComputableInPolyTime es eg))
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  have hfirst := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hgf hsel) BooleanListMachine.andComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfirst hnew) BooleanListMachine.andComputableInPolyTime

noncomputable def next (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Store (D := D) :=
  if go w hm R solve store then (MaintainedLinearRoundMachine.mixed w hm R solve store).2.2.1 else store

noncomputable def nextComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) (MaintainedEquationChartMachine.encoding (D := D)) (next w hm R solve) := by
  let es := MaintainedEquationChartMachine.encoding (D := D)
  let eg := MaintainedEquationChartMachine.resultEncoding
  have hmix := MaintainedLinearRoundMachine.mixedComputableInPolyTime w hm R solve hsolve
  have ht := MachineComposition.comp hmix (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding es eg)))
  have hn := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding es eg))
  have hs := MachineComposition.comp hn (productFirstTotalComputableInPolyTime es eg)
  exact ConditionalMachine.branchComputableInPolyTime es es ProductMachine.Symbol.separator
    (goComputableInPolyTime w hm R solve hsolve) hs (idComputableInPolyTime es)

noncomputable def advance (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Unit×State (D := D)) : State (D := D) :=
  if input.2.1 then (go w hm R solve input.2.2,next w hm R solve input.2.2) else input.2

noncomputable def advanceComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (encoding (D := D))) (encoding (D := D)) (advance w hm R solve) := by
  let es := MaintainedEquationChartMachine.encoding (D := D)
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (encoding (D := D))
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool es)
  have hstore := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool es)
  have hg := MachineComposition.comp hstore (goComputableInPolyTime w hm R solve hsolve)
  have hn := MachineComposition.comp hstore (nextComputableInPolyTime w hm R solve hsolve)
  exact ConditionalMachine.branchComputableInPolyTime _ (encoding (D := D)) ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hn) hs

theorem go_spec (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    go w hm R solve store=true ↔
      (MaintainedEquationChartMachine.run w hm store).1=true ∧
      MaintainedLinearRoundMachine.full w hm solve store=false ∧
      (MaintainedLinearRoundMachine.mixed w hm R solve store).2.1=true ∧
      (MaintainedLinearRoundMachine.mixed w hm R solve store).2.2.2.1=true := by
  simp only [go,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

theorem next_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    (next w hm R solve store).2=store.2 := by
  unfold next
  split
  · exact MaintainedMixedStepMachine.next_reference w hm solve _
  · rfl

theorem advance_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    (advance w hm R solve (a,state)).2.2=state.2.2 := by
  unfold advance
  split
  · exact next_reference w hm R solve _
  · rfl

theorem next_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    ((MaintainedEquationChartMachine.encoding (D := D)).encode (next w hm R solve store)).length ≤
      ((MaintainedEquationChartMachine.encoding (D := D)).encode store).length+MaintainedMixedCutMachine.rowBudget w hm store.2+1 := by
  unfold next
  split_ifs with hg
  · have hsel := ((go_spec w hm R solve store).mp hg).2.2.1
    let input := MaintainedLinearRoundMachine.stepInput w hm R solve store
    have hn := MaintainedMixedStepMachine.next_of_selected w hm solve input hsel
    have hsize := MaintainedMixedCutMachine.selected_row_encoded_length_le w hm solve
      (MaintainedMixedStepMachine.context w hm input) hsel
    change ((MaintainedEquationChartMachine.encoding (D := D)).encode (MaintainedMixedStepMachine.next w hm solve input)).length ≤ _
    rw [hn,MaintainedEquationChartMachine.encoding,ProductMachine.encoding_length,
      ProductMachine.encoding_length]
    dsimp only [MaintainedEquationChartMachine.append,MaintainedEquationChartMachine.rowsEncoding,FoldMachine.listEncoding]
    rw [FoldMachine.encodeList_append,List.length_append,FoldMachine.encodeList_cons,FoldMachine.encodeList_nil,
      List.length_append,List.length_map,List.length_cons,List.length_nil]
    dsimp only [input,MaintainedLinearRoundMachine.stepInput,MaintainedMixedStepMachine.context] at *
    change (IndexedPrimeEquationMachine.equationEncoding.encode
      (MaintainedMixedStepMachine.cut w hm solve (store,MaintainedLinearRoundMachine.query w hm R solve store)).2).length ≤ _ at hsize
    omega
  · omega

theorem advance_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (advance w hm R solve (a,state))).length ≤
      ((encoding (D := D)).encode state).length+MaintainedMixedCutMachine.rowBudget w hm state.2.2+1 := by
  unfold advance
  split
  · have h := next_encoded_length_le w hm R solve state.2
    rw [encoding,ProductMachine.encoding_length,ProductMachine.encoding_length]
    have hb (b : Bool) : (finEncodingBoolBool.encode b).length=1 := by cases b <;> rfl
    rw [hb,hb]
    dsimp only
    omega
  · dsimp only
    omega

theorem fold_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    (FoldMachine.fold (advance w hm R solve) xs state).2.2=state.2.2 := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_reference]

theorem fold_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (FoldMachine.fold (advance w hm R solve) xs state)).length ≤
      ((encoding (D := D)).encode state).length+xs.length*(MaintainedMixedCutMachine.rowBudget w hm state.2.2+1) := by
  induction xs generalizing state with
  | nil => simp only [FoldMachine.fold_nil,List.length_nil,Nat.zero_mul,Nat.add_zero,le_refl]
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    have hi := ih (advance w hm R solve (a,state))
    rw [advance_reference] at hi
    have hs := advance_encoded_length_le w hm R solve a state
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

noncomputable def prefixPolynomial (w : (Fin m→D)→D) (hm : 2 ≤ m) : Polynomial ℕ :=
  Polynomial.X+Polynomial.X*(MaintainedMixedCutMachine.rowPolynomial w hm+1)

theorem prefixSizeBound (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (encoding (D := D)) (advance w hm R solve) (prefixPolynomial w hm) := by
  intro xs state before after hdecomp
  let N := ((FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D))).encode (xs,state)).length
  have hn : N=(FoldMachine.encodeList (singletonEncoding Unit) xs).length+((encoding (D := D)).encode state).length+1 :=
    ProductMachine.encoding_length _ _ _
  have hcount : before.length ≤ N := by
    have hc := FoldMachine.length_le_encodeList_length (singletonEncoding Unit) xs
    have hb : before.length ≤ xs.length := by rw [hdecomp,List.length_append]; omega
    exact hb.trans (hc.trans (by omega))
  have hstate : ((encoding (D := D)).encode state).length ≤ N := by omega
  have href : ((ScopedInstanceMachine.encoding (D := D)).encode state.2.2).length ≤ N := by
    rw [encoding,ProductMachine.encoding_length,MaintainedEquationChartMachine.encoding,ProductMachine.encoding_length] at hstate
    omega
  have hr := (MaintainedMixedCutMachine.rowBudget_le_polynomial w hm state.2.2).trans
    (SerialProgram.natPolynomial_eval_monotone (MaintainedMixedCutMachine.rowPolynomial w hm) href)
  have hmul := Nat.mul_le_mul hcount (Nat.add_le_add_right hr 1)
  have hfold := fold_encoded_length_le w hm R solve before state
  simp only [prefixPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
  exact hfold.trans (Nat.add_le_add hstate hmul)

noncomputable def roundsComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D))) (encoding (D := D))
      (fun input=>FoldMachine.fold (advance w hm R solve) input.1 input.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (encoding (D := D)) (advance w hm R solve)
    (advanceComputableInPolyTime w hm R solve hsolve) (prefixPolynomial w hm) (prefixSizeBound w hm R solve)

noncomputable def slotsPerVariable (w : (Fin m→D)→D) (hm : 2 ≤ m) : ℕ :=
  (primePalette w hm).card*blockWidth w hm

noncomputable def fuel (w : (Fin m→D)→D) (hm : 2 ≤ m) (store : Store (D := D)) : List Unit :=
  store.2.1.flatMap (fun _=>List.replicate (slotsPerVariable w hm) ())++[()]

noncomputable def setup (w : (Fin m→D)→D) (hm : 2 ≤ m) (store : Store (D := D)) : List Unit×State (D := D) :=
  (fuel w hm store,(true,store))

noncomputable def setupComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D))) (setup w hm) := by
  let es := MaintainedEquationChartMachine.encoding (D := D)
  let eu := FoldMachine.listEncoding (singletonEncoding Unit)
  have href := productSecondTotalComputableInPolyTime MaintainedEquationChartMachine.rowsEncoding (ScopedInstanceMachine.encoding (D := D))
  have hnames := MachineComposition.comp href (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hmarkers := MachineComposition.comp hnames (encodedListMapComputableInPolyTime finEncodingNatBool eu
    (fun _=>List.replicate (slotsPerVariable w hm) ())
    (constantEncodedComputableInPolyTime finEncodingNatBool eu (List.replicate (slotsPerVariable w hm) ())))
  have hflat := MachineComposition.comp hmarkers (ListFlattenMachine.computableInPolyTime (singletonEncoding Unit))
  have hone := constantEncodedComputableInPolyTime es eu [()]
  have hfuel := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hflat hone)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))
  have htrue := constantEncodedComputableInPolyTime es finEncodingBoolBool true
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator htrue (idComputableInPolyTime es)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hfuel hs

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : State (D := D) :=
  FoldMachine.fold (advance w hm R solve) (setup w hm store).1 (setup w hm store).2

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) (encoding (D := D)) (run w hm R solve) :=
  MachineComposition.comp (setupComputableInPolyTime w hm) (roundsComputableInPolyTime w hm R solve hsolve)

noncomputable def outcome (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : MaintainedLinearRoundMachine.Result (D := D) :=
  MaintainedLinearRoundMachine.run w hm R solve (run w hm R solve store).2

noncomputable def outcomeComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D))
      (MaintainedLinearRoundMachine.resultEncoding (D := D)) (outcome w hm R solve) := by
  have hs := MachineComposition.comp (computableInPolyTime w hm R solve hsolve)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (MaintainedEquationChartMachine.encoding (D := D)))
  exact MachineComposition.comp hs (MaintainedLinearRoundMachine.computableInPolyTime w hm R solve hsolve)

theorem fuel_length (w : (Fin m→D)→D) (hm : 2 ≤ m) (store : Store (D := D)) :
    (fuel w hm store).length=slotsPerVariable w hm*store.2.1.length+1 := by
  have h (names : List ℕ) : (names.flatMap (fun _=>List.replicate (slotsPerVariable w hm) ())).length=
      slotsPerVariable w hm*names.length := by
    induction names with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,ih,Nat.mul_add,Nat.mul_one]; omega
  simp only [fuel,List.length_append,List.length_singleton,h]

theorem run_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    (run w hm R solve store).2.2=store.2 := fold_reference w hm R solve _ _

end ImpDichotomy.Complexity.MaintainedLinearIterationMachine

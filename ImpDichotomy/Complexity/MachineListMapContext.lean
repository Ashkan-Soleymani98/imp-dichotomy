import ImpDichotomy.Complexity.MachineListMap
import ImpDichotomy.Complexity.MachineConstantWord

/-!
# Uniform list mapping with an input context on a stack

The context is part of the input and can have unbounded encoded length. It is
retained in the fold accumulator and supplied to the checked element machine
at every iteration. It is never put in finite control or fixed as a program
parameter. The source machine's execution bound controls every output prefix.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def productSecondTotalComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea eb) eb Prod.snd := by
  classical
  by_cases h : Nonempty eb.Γ
  · exact productSecondComputableInPolyTime ea eb h.some
  · apply emptyEncodedOutputComputableInPolyTime
    intro pair
    cases hw : eb.encode pair.2 with
    | nil => rfl
    | cons b _ => exact False.elim (h ⟨b⟩)

namespace FoldMachine

variable {A B C : Type}

def mapContextStep (f : A × C → B) (pair : A × (C × List B)) : C × List B :=
  (pair.2.1, pair.2.2 ++ [f (pair.1, pair.2.1)])

theorem fold_mapContextStep (f : A × C → B) (xs : List A) (context : C) (initial : List B) :
    fold (mapContextStep f) xs (context, initial) =
      (context, initial ++ xs.map (fun a => f (a, context))) := by
  induction xs generalizing initial with
  | nil => simp only [fold_nil, List.map_nil, List.append_nil]
  | cons a xs ih =>
    simp only [fold_cons, mapContextStep, ih, List.map_cons,
      List.append_assoc, List.singleton_append]

noncomputable def mapContextStepComputableInPolyTime (eA : FinEncoding A) (eB : FinEncoding B)
    (eC : FinEncoding C) (f : A × C → B)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding eA eC) eB f) :
    TM2ComputableInPolyTime (ProductMachine.encoding eA (ProductMachine.encoding eC (listEncoding eB)))
      (ProductMachine.encoding eC (listEncoding eB)) (mapContextStep f) := by
  let eS := ProductMachine.encoding eC (listEncoding eB)
  have ha := productFirstTotalComputableInPolyTime eA eS
  have hs := productSecondComputableInPolyTime eA eS .separator
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime eC (listEncoding eB))
  have hl := MachineComposition.comp hs (productSecondComputableInPolyTime eC (listEncoding eB) .separator)
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hc
  have hvalue := MachineComposition.comp (MachineComposition.comp harg hf) (singletonComputableInPolyTime eB)
  have hlist := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hvalue) (appendComputableInPolyTime eB)
  have h := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hlist
  simpa only [Function.comp_def, mapContextStep, eS] using h

theorem mapContextStep_prefixSizeBound (eA : FinEncoding A) (eB : FinEncoding B)
    (eC : FinEncoding C) (f : A × C → B)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding eA eC) eB f) :
    PrefixSizeBound eA (ProductMachine.encoding eC (listEncoding eB))
      (mapContextStep f) (mapPrefixBound hf) := by
  intro xs state before after hdecomp
  rcases state with ⟨context, initial⟩
  let N := ((inputEncoding eA (ProductMachine.encoding eC (listEncoding eB))).encode
    (xs, (context, initial))).length
  have hN : N = (encodeList eA xs).length + (eC.encode context).length +
      (encodeList eB initial).length + 2 := by
    simp only [N, inputEncoding, ProductMachine.encoding_length]
    change (encodeList eA xs).length +
      ((eC.encode context).length + (encodeList eB initial).length + 1) + 1 = _
    omega
  have hbefore : (encodeList eA before).length + (eC.encode context).length + 1 ≤ N := by
    rw [hdecomp, encodeList_append, List.length_append] at hN
    omega
  have hcount : before.length ≤ N := by
    have h := length_le_encodeList_length eA before
    omega
  have helement (a : A) (ha : a ∈ before) :
      (eB.encode (f (a, context))).length ≤ N + MachineComposition.pushBound hf.tm * hf.time.eval N := by
    have haLen := item_length_le_encodeList_length eA before a ha
    have hinput : ((ProductMachine.encoding eA eC).encode (a, context)).length ≤ N := by
      rw [ProductMachine.encoding_length]
      change (eA.encode a).length + (eC.encode context).length + 1 ≤ N
      omega
    have hout := MachineComposition.outputsInTime_length hf.tm _ _ _ (hf.outputsFun (a, context))
    simp only [List.length_map] at hout
    have ht := SerialProgram.natPolynomial_eval_monotone hf.time hinput
    calc
      (eB.encode (f (a, context))).length ≤ ((ProductMachine.encoding eA eC).encode (a, context)).length +
          hf.time.eval ((ProductMachine.encoding eA eC).encode (a, context)).length *
            MachineComposition.pushBound hf.tm := hout
      _ ≤ N + hf.time.eval N * MachineComposition.pushBound hf.tm :=
        Nat.add_le_add hinput (Nat.mul_le_mul_right _ ht)
      _ = _ := by rw [Nat.mul_comm]
  have hmap := encodeList_map_length_le eB (fun a => f (a, context)) before _ helement
  have hmul := Nat.mul_le_mul_right
    (N + MachineComposition.pushBound hf.tm * hf.time.eval N + 1) hcount
  have hinit : (eC.encode context).length + (encodeList eB initial).length + 1 ≤ N := by omega
  have hfinal : ((ProductMachine.encoding eC (listEncoding eB)).encode
      (fold (mapContextStep f) before (context, initial))).length ≤
      N + N * (N + MachineComposition.pushBound hf.tm * hf.time.eval N + 1) := by
    rw [fold_mapContextStep, ProductMachine.encoding_length]
    change (eC.encode context).length + (encodeList eB (initial ++ before.map (fun a => f (a, context)))).length + 1 ≤ _
    rw [encodeList_append, List.length_append]
    have houtput := hmap.trans hmul
    omega
  simpa only [mapPrefixBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one] using hfinal

end FoldMachine

/-- Uniformly apply a checked element machine while retaining an input-sized
context, with all copying and iteration certified by actual finite machines. -/
noncomputable def encodedListMapWithContextComputableInPolyTime {A B C : Type}
    (eA : FinEncoding A) (eB : FinEncoding B) (eC : FinEncoding C) (f : A × C → B)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding eA eC) eB f) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding eA) eC)
      (FoldMachine.listEncoding eB) (fun pair => pair.1.map (fun a => f (a, pair.2))) := by
  let eL := FoldMachine.listEncoding eB
  let eS := ProductMachine.encoding eC eL
  let ein := ProductMachine.encoding (FoldMachine.listEncoding eA) eC
  have hstep := FoldMachine.mapContextStepComputableInPolyTime eA eB eC f hf
  have hfold := foldComputableInPolyTime eA eS (FoldMachine.mapContextStep f) hstep
    (FoldMachine.mapPrefixBound hf) (FoldMachine.mapContextStep_prefixSizeBound eA eB eC f hf)
  have hxs := productFirstTotalComputableInPolyTime (FoldMachine.listEncoding eA) eC
  have hc := productSecondTotalComputableInPolyTime (FoldMachine.listEncoding eA) eC
  have hempty := constantEncodedComputableInPolyTime ein eL ([] : List B)
  have hstate := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hempty
  have hinit := fanoutComputableInPolyTime ProductMachine.Symbol.separator hxs hstate
  have hrun := MachineComposition.comp hinit hfold
  have h := MachineComposition.comp hrun (productSecondComputableInPolyTime eC eL .separator)
  simpa only [Function.comp_def, FoldMachine.fold_mapContextStep, List.nil_append, eS, eL, ein] using h

end ImpDichotomy.Complexity

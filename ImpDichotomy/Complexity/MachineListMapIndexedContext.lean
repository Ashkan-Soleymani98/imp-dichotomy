import ImpDichotomy.Complexity.MachineListLength

/-! # Actual indexed list mapping with an unbounded input context

The current output-list length supplies the binary index, using the checked
list-length machine. The context and output accumulator remain on stacks.
Every source invocation has encoded length at most twice the original fold
input length, and the source machine's actual execution theorem bounds each
output item. No runtime or growing-state oracle is assumed.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace IndexedContextMapMachine

variable {A B C : Type}

def mapFrom (f : A × (ℕ × C) → B) (context : C) : ℕ → List A → List B
  | _, [] => []
  | start, a :: xs => f (a, (start, context)) :: mapFrom f context (start+1) xs

def step (f : A × (ℕ × C) → B) (pair : A × (C × List B)) : C × List B :=
  (pair.2.1, pair.2.2 ++ [f (pair.1, (pair.2.2.length, pair.2.1))])

theorem fold_step (f : A × (ℕ × C) → B) (xs : List A) (context : C) (initial : List B) :
    FoldMachine.fold (step f) xs (context, initial) =
      (context, initial ++ mapFrom f context initial.length xs) := by
  induction xs generalizing initial with
  | nil => simp only [FoldMachine.fold_nil, mapFrom, List.append_nil]
  | cons a xs ih =>
    simp only [FoldMachine.fold_cons, step, ih, mapFrom, List.length_append,
      List.length_singleton, List.append_assoc, List.singleton_append]

noncomputable def stepComputableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B)
    (ec : FinEncoding C) (f : A × (ℕ × C) → B)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)) eb f) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (ProductMachine.encoding ec (FoldMachine.listEncoding eb)))
      (ProductMachine.encoding ec (FoldMachine.listEncoding eb)) (step f) := by
  let es := ProductMachine.encoding ec (FoldMachine.listEncoding eb)
  have ha := productFirstTotalComputableInPolyTime ea es
  have hs := productSecondTotalComputableInPolyTime ea es
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime ec (FoldMachine.listEncoding eb))
  have hl := MachineComposition.comp hs (productSecondTotalComputableInPolyTime ec (FoldMachine.listEncoding eb))
  have hindex := MachineComposition.comp hl (ListLengthMachine.computableInPolyTime eb)
  have hidxc := fanoutComputableInPolyTime ProductMachine.Symbol.separator hindex hc
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hidxc
  have hvalue := MachineComposition.comp (MachineComposition.comp harg hf) (FoldMachine.singletonComputableInPolyTime eb)
  have hlist := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hvalue)
    (FoldMachine.appendComputableInPolyTime eb)
  simpa only [Function.comp_def, step, es] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hlist

private theorem encodeList_mapFrom_length_le (eb : FinEncoding B) (f : A × (ℕ × C) → B)
    (xs : List A) (context : C) (start bound : ℕ)
    (h : ∀ a ∈ xs, ∀ i, start ≤ i → i < start+xs.length →
      (eb.encode (f (a, (i, context)))).length ≤ bound) :
    (FoldMachine.encodeList eb (mapFrom f context start xs)).length ≤ xs.length*(bound+1) := by
  induction xs generalizing start with
  | nil => simp only [mapFrom, FoldMachine.encodeList_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons a xs ih =>
    have ha := h a List.mem_cons_self start le_rfl (by simp)
    have ht := ih (start+1) (by
      intro b hb i hlow hupp
      exact h b (List.mem_cons_of_mem _ hb) i (by omega) (by simp only [List.length_cons]; omega))
    simp only [mapFrom, FoldMachine.encodeList_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

noncomputable def prefixBound {ea : FinEncoding A} {eb : FinEncoding B} {ec : FinEncoding C}
    {f : A × (ℕ × C) → B}
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)) eb f) :
    Polynomial ℕ :=
  Polynomial.X + Polynomial.X * (2*Polynomial.X + Polynomial.C (MachineComposition.pushBound hf.tm) *
    hf.time.comp (2*Polynomial.X) + 1)

theorem prefixSizeBound (ea : FinEncoding A) (eb : FinEncoding B) (ec : FinEncoding C)
    (f : A × (ℕ × C) → B)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)) eb f) :
    FoldMachine.PrefixSizeBound ea (ProductMachine.encoding ec (FoldMachine.listEncoding eb))
      (step f) (prefixBound hf) := by
  intro xs state before after hdecomp
  rcases state with ⟨context, initial⟩
  let N := ((FoldMachine.inputEncoding ea (ProductMachine.encoding ec (FoldMachine.listEncoding eb))).encode
    (xs, (context, initial))).length
  have hN : N = (FoldMachine.encodeList ea xs).length + (ec.encode context).length +
      (FoldMachine.encodeList eb initial).length + 2 := by
    simp only [N, FoldMachine.inputEncoding, ProductMachine.encoding_length]
    change (FoldMachine.encodeList ea xs).length +
      ((ec.encode context).length + (FoldMachine.encodeList eb initial).length + 1) + 1 = _
    omega
  have hbefore : (FoldMachine.encodeList ea before).length + (ec.encode context).length +
      (FoldMachine.encodeList eb initial).length + 2 ≤ N := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append] at hN
    omega
  have hcount := FoldMachine.length_le_encodeList_length ea before
  have hinitcount := FoldMachine.length_le_encodeList_length eb initial
  have hbeforecount : before.length ≤ N := by omega
  have helement (a : A) (ha : a ∈ before) (i : ℕ)
      (hilow : initial.length ≤ i) (hiupp : i < initial.length+before.length) :
      (eb.encode (f (a, (i, context)))).length ≤ 2*N + MachineComposition.pushBound hf.tm * hf.time.eval (2*N) := by
    have haLen := FoldMachine.item_length_le_encodeList_length ea before a ha
    have hi : (encodeNat i).length ≤ N := by
      have hs : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
      rw [PrefixCodec.encodeNat_length]
      omega
    have hinput : ((ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)).encode
        (a, (i, context))).length ≤ 2*N := by
      simp only [ProductMachine.encoding_length]
      change (ea.encode a).length + ((encodeNat i).length + (ec.encode context).length + 1) + 1 ≤ _
      omega
    have hout := MachineComposition.outputsInTime_length hf.tm _ _ _ (hf.outputsFun (a, (i, context)))
    simp only [List.length_map] at hout
    have ht := SerialProgram.natPolynomial_eval_monotone hf.time hinput
    calc
      (eb.encode (f (a, (i, context)))).length ≤
          ((ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)).encode
            (a, (i, context))).length + hf.time.eval ((ProductMachine.encoding ea
              (ProductMachine.encoding finEncodingNatBool ec)).encode (a, (i, context))).length *
                MachineComposition.pushBound hf.tm := hout
      _ ≤ 2*N + hf.time.eval (2*N) * MachineComposition.pushBound hf.tm :=
        Nat.add_le_add hinput (Nat.mul_le_mul_right _ ht)
      _ = _ := by ac_rfl
  have hmap := encodeList_mapFrom_length_le eb f before context initial.length _ helement
  have hmul := Nat.mul_le_mul_right
    (2*N + MachineComposition.pushBound hf.tm * hf.time.eval (2*N)+1) hbeforecount
  have hfinal : ((ProductMachine.encoding ec (FoldMachine.listEncoding eb)).encode
      (FoldMachine.fold (step f) before (context, initial))).length ≤
      N + N*(2*N + MachineComposition.pushBound hf.tm * hf.time.eval (2*N)+1) := by
    rw [fold_step, ProductMachine.encoding_length]
    change (ec.encode context).length + (FoldMachine.encodeList eb
      (initial ++ mapFrom f context initial.length before)).length + 1 ≤ _
    rw [FoldMachine.encodeList_append, List.length_append]
    have houtput := hmap.trans hmul
    omega
  simpa only [prefixBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_ofNat] using hfinal

/-- Generic uniform indexed context mapping, with honest finite-machine runtime. -/
noncomputable def computableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B) (ec : FinEncoding C)
    (f : A × (ℕ × C) → B)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)) eb f) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ec)
      (FoldMachine.listEncoding eb) (fun pair => mapFrom f pair.2 0 pair.1) := by
  let el := FoldMachine.listEncoding eb
  let es := ProductMachine.encoding ec el
  let ein := ProductMachine.encoding (FoldMachine.listEncoding ea) ec
  have hstep := stepComputableInPolyTime ea eb ec f hf
  have hfold := foldComputableInPolyTime ea es (step f) hstep (prefixBound hf) (prefixSizeBound ea eb ec f hf)
  have hxs := productFirstTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec
  have hc := productSecondTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec
  have hempty := constantEncodedComputableInPolyTime ein el ([] : List B)
  have hstate := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hempty
  have hinit := fanoutComputableInPolyTime ProductMachine.Symbol.separator hxs hstate
  have hrun := MachineComposition.comp hinit hfold
  have h := MachineComposition.comp hrun (productSecondTotalComputableInPolyTime ec el)
  simpa only [Function.comp_def, fold_step, List.length_nil, List.nil_append, es, el, ein] using h

end IndexedContextMapMachine
end ImpDichotomy.Complexity

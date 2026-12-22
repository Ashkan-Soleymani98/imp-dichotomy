import ImpDichotomy.Complexity.MachineListOperations
import ImpDichotomy.Complexity.MachineFold
import ImpDichotomy.Complexity.MachineFanout

/-!
# Mapping a polynomial-time machine over an encoded list

The element function is an arbitrary checked machine, not a finite alphabet
map. The accumulator is an encoded list on a stack. Its size at every prefix
is bounded using the source machine's finite push count and actual execution
bound. The fold compiler then supplies a genuine polynomial execution bound.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def emptyEncodedOutputComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (f : A → B)
    (hempty : ∀ a, eb.encode (f a) = []) : TM2ComputableInPolyTime ea eb f := by
  letI := ea.ΓFin
  exact {
    tm := EmptyOutputMachine.computer ea.Γ eb.Γ
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun a := by
      change TM2OutputsInTime (EmptyOutputMachine.computer ea.Γ eb.Γ)
        ((ea.encode a).map id) (some ((eb.encode (f a)).map id))
        ((Polynomial.X + 1 : Polynomial ℕ).eval (ea.encode a).length)
      rw [hempty a]
      simpa only [List.map_id, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one] using EmptyOutputMachine.outputs (B := eb.Γ) (ea.encode a)
  }

noncomputable def productFirstTotalComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea eb) ea Prod.fst := by
  classical
  by_cases h : Nonempty ea.Γ
  · exact productFirstComputableInPolyTime ea eb h.some
  · apply emptyEncodedOutputComputableInPolyTime
    intro pair
    cases hw : ea.encode pair.1 with
    | nil => rfl
    | cons a _ => exact False.elim (h ⟨a⟩)

namespace FoldMachine

variable {A B : Type}

def mapStep (f : A → B) (pair : A × List B) : List B := pair.2 ++ [f pair.1]

theorem fold_mapStep (f : A → B) (xs : List A) (initial : List B) :
    fold (mapStep f) xs initial = initial ++ xs.map f := by
  induction xs generalizing initial with
  | nil => simp only [fold_nil, List.map_nil, List.append_nil]
  | cons a xs ih =>
    simp only [fold_cons, ih, mapStep, List.map_cons, List.append_assoc, List.singleton_append]

theorem encodeList_map_length_le (e : FinEncoding B) (f : A → B) (xs : List A)
    (bound : ℕ) (h : ∀ a ∈ xs, (e.encode (f a)).length ≤ bound) :
    (encodeList e (xs.map f)).length ≤ xs.length * (bound + 1) := by
  induction xs with
  | nil => simp only [List.map_nil, encodeList_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, encodeList_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

noncomputable def mapStepComputableInPolyTime (eA : FinEncoding A) (eB : FinEncoding B)
    (f : A → B) (hf : TM2ComputableInPolyTime eA eB f) :
    TM2ComputableInPolyTime (ProductMachine.encoding eA (listEncoding eB))
      (listEncoding eB) (mapStep f) := by
  have ha := MachineComposition.comp (productFirstTotalComputableInPolyTime eA (listEncoding eB)) hf
  have hvalue := MachineComposition.comp ha (singletonComputableInPolyTime eB)
  have hstate := productSecondComputableInPolyTime eA (listEncoding eB) .separator
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hstate hvalue
  have h := MachineComposition.comp hpair (appendComputableInPolyTime eB)
  simpa only [Function.comp_def, mapStep] using h

noncomputable def mapPrefixBound {ea : FinEncoding A} {eb : FinEncoding B} {f : A → B}
    (hf : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.X *
    (Polynomial.X + Polynomial.C (MachineComposition.pushBound hf.tm) * hf.time + 1)

theorem mapStep_prefixSizeBound (eA : FinEncoding A) (eB : FinEncoding B)
    (f : A → B) (hf : TM2ComputableInPolyTime eA eB f) :
    PrefixSizeBound eA (listEncoding eB) (mapStep f) (mapPrefixBound hf) := by
  intro xs initial before after hdecomp
  let N := ((inputEncoding eA (listEncoding eB)).encode (xs, initial)).length
  have hN : N = (encodeList eA xs).length + (encodeList eB initial).length + 1 :=
    ProductMachine.encoding_length _ _ _
  have hbefore : (encodeList eA before).length ≤ N := by
    rw [hdecomp, encodeList_append, List.length_append] at hN
    omega
  have hcount : before.length ≤ N := (length_le_encodeList_length eA before).trans hbefore
  have helement (a : A) (ha : a ∈ before) :
      (eB.encode (f a)).length ≤ N + MachineComposition.pushBound hf.tm * hf.time.eval N := by
    have hinput : (eA.encode a).length ≤ N :=
      (item_length_le_encodeList_length eA before a ha).trans hbefore
    have hout := MachineComposition.outputsInTime_length hf.tm _ _ _ (hf.outputsFun a)
    simp only [List.length_map] at hout
    have ht := SerialProgram.natPolynomial_eval_monotone hf.time hinput
    calc
      (eB.encode (f a)).length ≤ (eA.encode a).length +
          hf.time.eval (eA.encode a).length * MachineComposition.pushBound hf.tm := hout
      _ ≤ N + hf.time.eval N * MachineComposition.pushBound hf.tm :=
        Nat.add_le_add hinput (Nat.mul_le_mul_right _ ht)
      _ = _ := by rw [Nat.mul_comm]
  have hmap := encodeList_map_length_le eB f before _ helement
  have hmul := Nat.mul_le_mul_right
    (N + MachineComposition.pushBound hf.tm * hf.time.eval N + 1) hcount
  have hinit : (encodeList eB initial).length ≤ N := by omega
  have hfinal : (encodeList eB (fold (mapStep f) before initial)).length ≤
      N + N * (N + MachineComposition.pushBound hf.tm * hf.time.eval N + 1) := by
    rw [fold_mapStep, encodeList_append, List.length_append]
    exact Nat.add_le_add hinit (hmap.trans hmul)
  simpa only [mapPrefixBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, listEncoding] using hfinal

end FoldMachine

/-- Apply any checked polynomial-time machine to each element of an explicitly
encoded list, including empty element words and empty encoding alphabets. -/
noncomputable def encodedListMapComputableInPolyTime {A B : Type}
    (eA : FinEncoding A) (eB : FinEncoding B) (f : A → B)
    (hf : TM2ComputableInPolyTime eA eB f) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding eA) (FoldMachine.listEncoding eB) (List.map f) := by
  have hstep := FoldMachine.mapStepComputableInPolyTime eA eB f hf
  have hfold := foldComputableInPolyTime eA (FoldMachine.listEncoding eB) (FoldMachine.mapStep f)
    hstep (FoldMachine.mapPrefixBound hf) (FoldMachine.mapStep_prefixSizeBound eA eB f hf)
  have hempty := encodedFilterMapComputableInPolyTime (FoldMachine.listEncoding eA)
    (FoldMachine.listEncoding eB) (fun _ => ([] : List B)) (fun _ => none) .separator (by
      intro xs
      simp [FoldMachine.listEncoding, FoldMachine.encodeList_nil])
  have hinit := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime (FoldMachine.listEncoding eA)) hempty
  have h := MachineComposition.comp hinit hfold
  simpa only [Function.comp_def, FoldMachine.fold_mapStep, List.nil_append] using h

end ImpDichotomy.Complexity

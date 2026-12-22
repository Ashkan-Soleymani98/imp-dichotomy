import ImpDichotomy.Complexity.MachineNatSort

/-! # Genuine insertion sorting for any machine-decidable relation

The element encoding and comparator certificate are explicit. Sorting merely
permutes the source words, so the fold-size bounds depend on encoded input
length rather than the numeric values of any keys.
-/

namespace ImpDichotomy.Complexity.EncodedListSortMachine

open Turing Computability MachineComposition

variable {A : Type}

abbrev State (A : Type) := A × (Bool × List A)

def encoding (ea : FinEncoding A) : FinEncoding (List A) := FoldMachine.listEncoding ea

def stateEncoding (ea : FinEncoding A) : FinEncoding (State A) := ProductMachine.encoding ea
  (ProductMachine.encoding finEncodingBoolBool (encoding ea))

def step (r : A → A → Prop) [DecidableRel r] (pair : A × State A) : State A :=
  let a:=pair.2.1
  let done:=pair.2.2.1
  let out:=pair.2.2.2
  let hit:=decide (r a pair.1)
  (a,((if done then true else hit),out ++ (if done then [pair.1] else if hit then [a,pair.1] else [pair.1])))

def finish (state : State A) : List A := state.2.2 ++ (if state.2.1 then [] else [state.1])

noncomputable def stepComputableInPolyTime (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r]
    (hcmp : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair => decide (r pair.1 pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (stateEncoding ea)) (stateEncoding ea) (step r) := by
  let el := encoding ea
  let ein := ProductMachine.encoding ea (stateEncoding ea)
  have hx := productFirstTotalComputableInPolyTime ea (stateEncoding ea)
  have hs := productSecondTotalComputableInPolyTime ea (stateEncoding ea)
  have ha := MachineComposition.comp hs (productFirstTotalComputableInPolyTime ea
    (ProductMachine.encoding finEncodingBoolBool el))
  have hdout := MachineComposition.comp hs (productSecondTotalComputableInPolyTime ea
    (ProductMachine.encoding finEncodingBoolBool el))
  have hd := MachineComposition.comp hdout (productFirstTotalComputableInPolyTime finEncodingBoolBool el)
  have ho := MachineComposition.comp hdout (productSecondTotalComputableInPolyTime finEncodingBoolBool el)
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hx) hcmp
  have hxlist := MachineComposition.comp hx (FoldMachine.singletonComputableInPolyTime ea)
  have halist := MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime ea)
  have haxlist := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator halist hxlist)
    (FoldMachine.appendComputableInPolyTime ea)
  have hnew := ConditionalMachine.branchComputableInPolyTime ein el .separator ht haxlist hxlist
  have htobe := ConditionalMachine.branchComputableInPolyTime ein el .separator hd hxlist hnew
  have hout := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho htobe)
    (FoldMachine.appendComputableInPolyTime ea)
  have hdone := ConditionalMachine.branchComputableInPolyTime ein finEncodingBoolBool .separator hd
    (constantEncodedComputableInPolyTime ein finEncodingBoolBool true) ht
  simpa only [Function.comp_def,step,ein,stateEncoding,Bool.cond_eq_ite,el] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdone hout)

noncomputable def finishComputableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (stateEncoding ea) (encoding ea) finish := by
  have ha := productFirstTotalComputableInPolyTime ea (ProductMachine.encoding finEncodingBoolBool (encoding ea))
  have hc := productSecondTotalComputableInPolyTime ea (ProductMachine.encoding finEncodingBoolBool (encoding ea))
  have hd := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool (encoding ea))
  have ho := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool (encoding ea))
  have hn := constantEncodedComputableInPolyTime (stateEncoding ea) (encoding ea) []
  have hy := MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime ea)
  have ht := ConditionalMachine.branchComputableInPolyTime (stateEncoding ea) (encoding ea) .separator hd hn hy
  simpa only [Function.comp_def,finish,stateEncoding] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho ht) (FoldMachine.appendComputableInPolyTime ea)

def potential (ea : FinEncoding A) (s : State A) : ℕ := (FoldMachine.encodeList ea s.2.2).length+
  if s.2.1 then 0 else (ea.encode s.1).length+1

theorem potential_step (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r] (x : A) (s : State A) :
    potential ea (step r (x,s))=potential ea s+(ea.encode x).length+1 := by
  rcases s with ⟨a,done,out⟩
  cases done <;> by_cases h:r a x <;>
    simp [step,potential,h,FoldMachine.encodeList_append,FoldMachine.encodeList_cons,
      FoldMachine.encodeList_nil,List.length_append,List.length_map] <;> omega

theorem fold_potential (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r] (xs : List A) (s : State A) :
    potential ea (FoldMachine.fold (step r) xs s)=potential ea s+(FoldMachine.encodeList ea xs).length := by
  induction xs generalizing s with
  | nil => simp [FoldMachine.fold_nil,FoldMachine.encodeList_nil]
  | cons x xs ih =>
    rw [FoldMachine.fold_cons,ih,potential_step]
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem fold_item (r : A → A → Prop) [DecidableRel r] (xs : List A) (s : State A) :
    (FoldMachine.fold (step r) xs s).1=s.1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [FoldMachine.fold_cons,ih]; rfl

theorem prefixSizeBound (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r] :
    FoldMachine.PrefixSizeBound ea (stateEncoding ea) (step r) (2*Polynomial.X+1) := by
  intro xs initial before after hdecomp
  have hp := fold_potential ea r before initial
  have hn := fold_item r before initial
  have hout : (FoldMachine.encodeList ea (FoldMachine.fold (step r) before initial).2.2).length ≤
      potential ea (FoldMachine.fold (step r) before initial) := Nat.le_add_right _ _
  have hp0 : potential ea initial ≤ (FoldMachine.encodeList ea initial.2.2).length+(ea.encode initial.1).length+1 := by
    unfold potential; split <;> omega
  rw [FoldMachine.inputEncoding,ProductMachine.encoding_length]
  simp only [stateEncoding,ProductMachine.encoding_length,finEncodingBoolBool,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]
  change (ea.encode (FoldMachine.fold (step r) before initial).1).length+
      (1+(FoldMachine.encodeList ea (FoldMachine.fold (step r) before initial).2.2).length+1)+1 ≤
    2*((FoldMachine.encodeList ea xs).length+
      ((ea.encode initial.1).length+(1+(FoldMachine.encodeList ea initial.2.2).length+1)+1)+1)+1
  rw [hn]
  rw [hdecomp,FoldMachine.encodeList_append,List.length_append]
  omega

theorem finish_fold (r : A → A → Prop) [DecidableRel r] (xs : List A) (a : A) (done : Bool) (out : List A) :
    finish (FoldMachine.fold (step r) xs (a,(done,out))) =
      out ++ if done then xs else List.orderedInsert r a xs := by
  induction xs generalizing done out with
  | nil => cases done <;> simp [finish,FoldMachine.fold_nil,List.orderedInsert]
  | cons x xs ih =>
    rw [FoldMachine.fold_cons]
    cases done <;> by_cases h:r a x <;>
      simp only [step,h,decide_true,decide_false,Bool.false_eq_true,reduceIte] <;>
      rw [ih] <;> simp [List.orderedInsert,h,List.append_assoc]

noncomputable def insertComputableInPolyTime (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r]
    (hcmp : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair => decide (r pair.1 pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (encoding ea)) (encoding ea)
      (fun pair : A × List A => List.orderedInsert r pair.1 pair.2) := by
  let ein := ProductMachine.encoding ea (encoding ea)
  have ha := productFirstTotalComputableInPolyTime ea (encoding ea)
  have hx := productSecondTotalComputableInPolyTime ea (encoding ea)
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      (constantEncodedComputableInPolyTime ein finEncodingBoolBool false)
      (constantEncodedComputableInPolyTime ein (encoding ea) []))
  have hf := foldComputableInPolyTime ea (stateEncoding ea) (step r) (stepComputableInPolyTime ea r hcmp)
    (2*Polynomial.X+1) (prefixSizeBound ea r)
  have ht := MachineComposition.comp (MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hs) hf) (finishComputableInPolyTime ea)
  exact { ht with
    outputsFun p := by
      simpa only [Function.comp_def,ein,finish_fold,Bool.false_eq_true,reduceIte,List.nil_append] using ht.outputsFun p }

theorem insert_encoded_length (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r] (a : A) (xs : List A) :
    (FoldMachine.encodeList ea (List.orderedInsert r a xs)).length =
      (FoldMachine.encodeList ea xs).length+(ea.encode a).length+1 := by
  induction xs with
  | nil => simp [List.orderedInsert,FoldMachine.encodeList_cons,FoldMachine.encodeList_nil]
  | cons x xs ih =>
    by_cases h:r a x <;> simp only [List.orderedInsert,h,reduceIte,FoldMachine.encodeList_cons,
      List.length_append,List.length_map,List.length_cons]
    · omega
    · rw [ih]; omega

theorem sortFold_length (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r] (xs initial : List A) :
    (FoldMachine.encodeList ea
      (FoldMachine.fold (fun p : A × List A => List.orderedInsert r p.1 p.2) xs initial)).length =
      (FoldMachine.encodeList ea xs).length+(FoldMachine.encodeList ea initial).length := by
  induction xs generalizing initial with
  | nil => simp [FoldMachine.fold_nil,FoldMachine.encodeList_nil]
  | cons x xs ih =>
    rw [FoldMachine.fold_cons,ih,insert_encoded_length]
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem sortPrefixSizeBound (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r] :
    FoldMachine.PrefixSizeBound ea (encoding ea)
      (fun p : A × List A => List.orderedInsert r p.1 p.2) Polynomial.X := by
  intro xs initial before after hdecomp
  change (FoldMachine.encodeList ea _).length ≤ _
  rw [sortFold_length,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  simp only [Polynomial.eval_X]
  change _ ≤ (FoldMachine.encodeList ea xs).length+(FoldMachine.encodeList ea initial).length+1
  rw [hdecomp,FoldMachine.encodeList_append,List.length_append]
  omega

theorem fold_reverse (r : A → A → Prop) [DecidableRel r] (xs : List A) :
    FoldMachine.fold (fun p : A × List A => List.orderedInsert r p.1 p.2) xs.reverse [] = xs.insertionSort r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,FoldMachine.fold_append,FoldMachine.fold_cons,FoldMachine.fold_nil,ih]
    rfl

noncomputable def computableInPolyTime (ea : FinEncoding A) (r : A → A → Prop) [DecidableRel r]
    (hcmp : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair => decide (r pair.1 pair.2))) :
    TM2ComputableInPolyTime (encoding ea) (encoding ea) (List.insertionSort r) := by
  have hr := EncodedListReverseMachine.computableInPolyTime ea
  have hf := foldComputableInPolyTime ea (encoding ea)
    (fun p : A × List A => List.orderedInsert r p.1 p.2) (insertComputableInPolyTime ea r hcmp)
    Polynomial.X (sortPrefixSizeBound ea r)
  have hs := foldFromFixedComputableInPolyTime ea (encoding ea)
    (fun p : A × List A => List.orderedInsert r p.1 p.2) [] hf
  exact { (MachineComposition.comp hr hs) with
    outputsFun p := by
      simpa only [Function.comp_def,fold_reverse] using (MachineComposition.comp hr hs).outputsFun p }

end ImpDichotomy.Complexity.EncodedListSortMachine

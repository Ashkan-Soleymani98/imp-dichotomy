import ImpDichotomy.Complexity.MachineListDedup
import ImpDichotomy.Complexity.MachineTermValidation
import Mathlib.Data.List.Sort

/-! # Actual insertion sorting of binary-natural lists

Both scans use encoded-list folds. An insertion retains the number on a
stack and a single finite Boolean indicating whether it has been emitted.
The pending item contributes to a conserved encoded-length potential, so
all actual prefix states have linear size in the insertion input. The outer
sort likewise preserves the total encoded size of its items.
-/

namespace ImpDichotomy.Complexity.NatSortMachine

open Turing Computability MachineComposition

abbrev encoding := FoldMachine.listEncoding finEncodingNatBool
abbrev State := ℕ × (Bool × List ℕ)

def stateEncoding : FinEncoding State := ProductMachine.encoding finEncodingNatBool
  (ProductMachine.encoding finEncodingBoolBool encoding)

def step (pair : ℕ × State) : State :=
  let a:=pair.2.1
  let done:=pair.2.2.1
  let out:=pair.2.2.2
  let hit:=decide (a≤pair.1)
  (a,((if done then true else hit),out ++ (if done then [pair.1] else if hit then [a,pair.1] else [pair.1])))

def finish (state : State) : List ℕ :=
  state.2.2 ++ (if state.2.1 then [] else [state.1])

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool stateEncoding) stateEncoding step := by
  let ein := ProductMachine.encoding finEncodingNatBool stateEncoding
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool stateEncoding
  have hs := productSecondTotalComputableInPolyTime finEncodingNatBool stateEncoding
  have ha := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingNatBool
    (ProductMachine.encoding finEncodingBoolBool encoding))
  have hdout := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingNatBool
    (ProductMachine.encoding finEncodingBoolBool encoding))
  have hd := MachineComposition.comp hdout (productFirstTotalComputableInPolyTime finEncodingBoolBool encoding)
  have ho := MachineComposition.comp hdout (productSecondTotalComputableInPolyTime finEncodingBoolBool encoding)
  have hcmp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hx)
    TermValidationMachine.natLessEqualComputableInPolyTime
  have hxlist := MachineComposition.comp hx (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have halist := MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have haxlist := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator halist hxlist)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  have hnew := ConditionalMachine.branchComputableInPolyTime ein encoding .separator hcmp haxlist hxlist
  have htobe := ConditionalMachine.branchComputableInPolyTime ein encoding .separator hd hxlist hnew
  have hout := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho htobe)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  have htrue := constantEncodedComputableInPolyTime ein finEncodingBoolBool true
  have hdone := ConditionalMachine.branchComputableInPolyTime ein finEncodingBoolBool .separator hd htrue hcmp
  simpa only [Function.comp_def,step,ein,stateEncoding,Bool.cond_eq_ite] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdone hout)

noncomputable def finishComputableInPolyTime :
    TM2ComputableInPolyTime stateEncoding encoding finish := by
  have ha := productFirstTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingBoolBool encoding)
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingBoolBool encoding)
  have hd := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool encoding)
  have ho := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool encoding)
  have hn := constantEncodedComputableInPolyTime stateEncoding encoding []
  have hy := MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have ht := ConditionalMachine.branchComputableInPolyTime stateEncoding encoding .separator hd hn hy
  simpa only [Function.comp_def,finish,stateEncoding] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho ht) (FoldMachine.appendComputableInPolyTime finEncodingNatBool)

def potential (s : State) : ℕ := (FoldMachine.encodeList finEncodingNatBool s.2.2).length+
  if s.2.1 then 0 else (encodeNat s.1).length+1

theorem potential_step (x : ℕ) (s : State) :
    potential (step (x,s))=potential s+(encodeNat x).length+1 := by
  rcases s with ⟨a,done,out⟩
  cases done <;> by_cases h:a≤x <;>
    simp [step,potential,h,FoldMachine.encodeList_append,FoldMachine.encodeList_cons,
      FoldMachine.encodeList_nil,finEncodingNatBool,encodingNatBool,List.length_append,List.length_map] <;> omega

theorem fold_potential (xs : List ℕ) (s : State) :
    potential (FoldMachine.fold step xs s)=potential s+(FoldMachine.encodeList finEncodingNatBool xs).length := by
  induction xs generalizing s with
  | nil => simp [FoldMachine.fold_nil,FoldMachine.encodeList_nil]
  | cons x xs ih =>
    rw [FoldMachine.fold_cons,ih,potential_step]
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    change potential s+(encodeNat x).length+1+_ = potential s+((encodeNat x).length+_)
    omega

theorem fold_number (xs : List ℕ) (s : State) : (FoldMachine.fold step xs s).1=s.1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [FoldMachine.fold_cons,ih]; rfl

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound finEncodingNatBool stateEncoding step (2*Polynomial.X+1) := by
  intro xs initial before after hdecomp
  have hp := fold_potential before initial
  have hn := fold_number before initial
  have hout : (FoldMachine.encodeList finEncodingNatBool (FoldMachine.fold step before initial).2.2).length ≤
      potential (FoldMachine.fold step before initial) := Nat.le_add_right _ _
  have hp0 : potential initial ≤ (FoldMachine.encodeList finEncodingNatBool initial.2.2).length+(encodeNat initial.1).length+1 := by
    unfold potential; split <;> omega
  rw [FoldMachine.inputEncoding,ProductMachine.encoding_length]
  simp only [stateEncoding,ProductMachine.encoding_length,finEncodingBoolBool,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]
  change (encodeNat (FoldMachine.fold step before initial).1).length+
      (1+(FoldMachine.encodeList finEncodingNatBool (FoldMachine.fold step before initial).2.2).length+1)+1 ≤
    2*((FoldMachine.encodeList finEncodingNatBool xs).length+
      ((encodeNat initial.1).length+(1+(FoldMachine.encodeList finEncodingNatBool initial.2.2).length+1)+1)+1)+1
  rw [hn]
  rw [hdecomp,FoldMachine.encodeList_append,List.length_append]
  omega

theorem finish_fold (xs : List ℕ) (a : ℕ) (done : Bool) (out : List ℕ) :
    finish (FoldMachine.fold step xs (a,(done,out))) =
      out ++ if done then xs else List.orderedInsert (· ≤ ·) a xs := by
  induction xs generalizing done out with
  | nil => cases done <;> simp [finish,FoldMachine.fold_nil,List.orderedInsert]
  | cons x xs ih =>
    rw [FoldMachine.fold_cons]
    cases done <;> by_cases h:a≤x <;>
      simp only [step,h,decide_true,decide_false,
        Bool.false_eq_true,reduceIte] <;>
      rw [ih] <;> simp [List.orderedInsert,h,List.append_assoc]

noncomputable def insertComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool encoding) encoding
      (fun pair : ℕ × List ℕ => List.orderedInsert (· ≤ ·) pair.1 pair.2) := by
  let ein := ProductMachine.encoding finEncodingNatBool encoding
  have ha := productFirstTotalComputableInPolyTime finEncodingNatBool encoding
  have hx := productSecondTotalComputableInPolyTime finEncodingNatBool encoding
  have hd := constantEncodedComputableInPolyTime ein finEncodingBoolBool false
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
      (constantEncodedComputableInPolyTime ein encoding []))
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hs
  have hf := foldComputableInPolyTime finEncodingNatBool stateEncoding step stepComputableInPolyTime
    (2*Polynomial.X+1) prefixSizeBound
  have ht := MachineComposition.comp (MachineComposition.comp harg hf) finishComputableInPolyTime
  exact { ht with
    outputsFun p := by
      simpa only [Function.comp_def,ein,finish_fold,Bool.false_eq_true,reduceIte,List.nil_append] using ht.outputsFun p }

theorem insert_encoded_length (a : ℕ) (xs : List ℕ) :
    (FoldMachine.encodeList finEncodingNatBool (List.orderedInsert (· ≤ ·) a xs)).length =
      (FoldMachine.encodeList finEncodingNatBool xs).length+(encodeNat a).length+1 := by
  induction xs with
  | nil => simp [List.orderedInsert,FoldMachine.encodeList_cons,FoldMachine.encodeList_nil,finEncodingNatBool,encodingNatBool]
  | cons x xs ih =>
    by_cases h:a≤x <;> simp only [List.orderedInsert,h,reduceIte,FoldMachine.encodeList_cons,
      List.length_append,List.length_map,List.length_cons]
    · change (encodeNat a).length+((encodeNat x).length+_+1)+1 = _
      change _ = (encodeNat x).length+(_+1)+(encodeNat a).length+1
      omega
    · rw [ih]
      change (encodeNat x).length+(_+1) = (encodeNat x).length+(_+1)+(encodeNat a).length+1
      omega

theorem sortFold_length (xs initial : List ℕ) :
    (FoldMachine.encodeList finEncodingNatBool
      (FoldMachine.fold (fun p : ℕ × List ℕ => List.orderedInsert (· ≤ ·) p.1 p.2) xs initial)).length =
      (FoldMachine.encodeList finEncodingNatBool xs).length+(FoldMachine.encodeList finEncodingNatBool initial).length := by
  induction xs generalizing initial with
  | nil => simp [FoldMachine.fold_nil,FoldMachine.encodeList_nil]
  | cons x xs ih =>
    rw [FoldMachine.fold_cons,ih,insert_encoded_length]
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    change _ = (encodeNat x).length+_+_
    omega

theorem sortPrefixSizeBound :
    FoldMachine.PrefixSizeBound finEncodingNatBool encoding
      (fun p : ℕ × List ℕ => List.orderedInsert (· ≤ ·) p.1 p.2) Polynomial.X := by
  intro xs initial before after hdecomp
  change (FoldMachine.encodeList finEncodingNatBool _).length ≤ _
  rw [sortFold_length,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  simp only [Polynomial.eval_X]
  change _ ≤ (FoldMachine.encodeList finEncodingNatBool xs).length+(FoldMachine.encodeList finEncodingNatBool initial).length+1
  rw [hdecomp,FoldMachine.encodeList_append,List.length_append]
  omega

theorem fold_reverse (xs : List ℕ) :
    FoldMachine.fold (fun p : ℕ × List ℕ => List.orderedInsert (· ≤ ·) p.1 p.2) xs.reverse [] =
      xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,FoldMachine.fold_append,FoldMachine.fold_cons,FoldMachine.fold_nil,ih]
    rfl

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding encoding (List.insertionSort (· ≤ ·)) := by
  have hr := EncodedListReverseMachine.computableInPolyTime finEncodingNatBool
  have hf := foldComputableInPolyTime finEncodingNatBool encoding
    (fun p : ℕ × List ℕ => List.orderedInsert (· ≤ ·) p.1 p.2) insertComputableInPolyTime
    Polynomial.X sortPrefixSizeBound
  have hs := foldFromFixedComputableInPolyTime finEncodingNatBool encoding
    (fun p : ℕ × List ℕ => List.orderedInsert (· ≤ ·) p.1 p.2) [] hf
  exact { (MachineComposition.comp hr hs) with
    outputsFun p := by
      simpa only [Function.comp_def,fold_reverse] using (MachineComposition.comp hr hs).outputsFun p }

end ImpDichotomy.Complexity.NatSortMachine

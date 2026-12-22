import ImpDichotomy.Complexity.HomogeneousCircuitInitialBounds

/-! # A common-denominator invariant for every actual raw circuit step

The index family includes every row/coordinate with zero fallback. The
invariant consequently covers malformed references, empty and ragged arrays
as well as valid circuits, using the same additive bit budget.
-/

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

open Reduction.Homogeneous

def entryValue (row : Row) (i : ℕ) : ℚ := (IndexedPolynomialMachine.lookupValue (i,row)).value

theorem addRows_value (a b : Row) (i : ℕ) :
    entryValue (addRows (a,b)) i=if i<a.length then entryValue a i+entryValue b i else 0 := by
  have hm:=RationalRowMachine.mapFrom_ofFn addEntry b 0 a.length a.get
  rw [List.ofFn_get] at hm
  unfold addRows
  rw [hm]
  unfold entryValue
  simp only [IndexedPolynomialMachine.lookupValue,List.getElem?_ofFn]
  split_ifs with hi
  · simp only [Option.getD_some,addEntry,Nat.zero_add,NormalizedFractionMachine.value_add,List.get_eq_getElem]
    simp only [IndexedPolynomialMachine.lookupValue,List.getElem?_eq_getElem hi,Option.getD_some]
  · simp only [Option.getD_none,RationalCoefficient.value_rawZero]

theorem scaleRows_value (a : Row) (c : RationalCoefficient) (i : ℕ) :
    entryValue (RationalRowMachine.scale (a,c)) i=if i<a.length then c.value*entryValue a i else 0 := by
  unfold RationalRowMachine.scale entryValue IndexedPolynomialMachine.lookupValue
  rw [List.getElem?_map]
  cases hi : a[i]? with
  | none =>
    have hn : ¬i<a.length := Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hi)
    simp [hn,RationalCoefficient.value_rawZero]
  | some v =>
    have hp : i<a.length := (List.getElem?_eq_some_iff.mp hi).choose
    simp [hp,NormalizedFractionMachine.value_mul,mul_comm]

theorem coordinateValue_left (rows : List Row) (newRow : Row) (r c : ℕ) (hr : r<rows.length) :
    coordinateValue (rows++[newRow]) (r,c)=coordinateValue rows (r,c) := by
  unfold coordinateValue lookupRow
  rw [List.getElem?_append_left hr]

theorem coordinateValue_last (rows : List Row) (newRow : Row) (c : ℕ) :
    coordinateValue (rows++[newRow]) (rows.length,c)=entryValue newRow c := by
  unfold coordinateValue lookupRow entryValue
  rw [List.getElem?_append_right (by omega),Nat.sub_self]
  rfl

theorem coordinateValue_of_ge (rows : List Row) (r c : ℕ) (hr : rows.length≤r) :
    coordinateValue rows (r,c)=0 := by
  unfold coordinateValue lookupRow
  rw [List.getElem?_eq_none (by omega)]
  simp only [Option.getD_none,IndexedPolynomialMachine.lookupValue,List.getElem?_nil,Option.getD_none,RationalCoefficient.value_rawZero]

def gateCost (g : Gate) : ℕ := if g.1 then coefficientCost g.2.1 else 1

theorem step_commonDenominator (g : Gate) (rows : List Row) (B : ℕ)
    (h : CommonDenominatorBound (coordinateValue rows) B) :
    CommonDenominatorBound (coordinateValue (step (g,rows))) (B+gateCost g) := by
  classical
  let a : ℕ → ℕ × ℕ := fun c => (g.2.2.1,c)
  let b : ℕ → ℕ × ℕ := fun c => (g.2.2.2,c)
  let pick : ℕ × ℕ → (ℕ × ℕ) ⊕ ℕ := fun p =>
    if p.1<rows.length then .inl p
    else if p.1=rows.length ∧ p.2<(firstRow (g,rows)).length then .inr p.2
    else .inl (rows.length,0)
  have hz : coordinateValue rows (rows.length,0)=0 := coordinateValue_of_ge rows _ _ le_rfl
  have heq (newValues : ℕ → ℚ)
      (hnew : ∀ c,entryValue (evaluateGate (g,rows)) c=
        if c<(firstRow (g,rows)).length then newValues c else 0) :
      coordinateValue (step (g,rows))=(Sum.elim (coordinateValue rows) newValues) ∘ pick := by
    funext p
    rcases p with ⟨r,c⟩
    dsimp only [step,Function.comp_def,pick]
    by_cases hr : r<rows.length
    · simp only [hr,↓reduceIte,Sum.elim_inl]
      exact coordinateValue_left rows _ r c hr
    · simp only [hr,↓reduceIte]
      by_cases he : r=rows.length
      · subst r
        rw [coordinateValue_last,hnew]
        by_cases hc : c<(firstRow (g,rows)).length <;> simp [hc,hz]
      · have hg : (rows++[evaluateGate (g,rows)]).length≤r := by simp only [List.length_append,List.length_singleton]; omega
        rw [coordinateValue_of_ge _ r c hg]
        simp [he,hz]
  cases ht : g.1 with
  | false =>
    have hb := (h.add_family a b).comp pick
    have hn : ∀ c,entryValue (evaluateGate (g,rows)) c=
        if c<(firstRow (g,rows)).length then coordinateValue rows (a c)+coordinateValue rows (b c) else 0 := by
      intro c
      simpa only [evaluateGate,ht,↓reduceIte,firstRow,secondRow,coordinateValue,entryValue,a,b] using
        addRows_value (firstRow (g,rows)) (secondRow (g,rows)) c
    rw [heq _ hn]
    simpa only [gateCost,ht,↓reduceIte] using hb
  | true =>
    have hb := (h.scale_family g.2.1.value a).comp pick
    have hn : ∀ c,entryValue (evaluateGate (g,rows)) c=
        if c<(firstRow (g,rows)).length then g.2.1.value*coordinateValue rows (a c) else 0 := by
      intro c
      simpa only [evaluateGate,ht,↓reduceIte,firstRow,coordinateValue,entryValue,a] using
        scaleRows_value (firstRow (g,rows)) g.2.1 c
    rw [heq _ hn]
    simpa only [gateCost,ht,↓reduceIte,coefficientCost,Nat.add_assoc] using hb

def gatesBudget (gates : List Gate) : ℕ := (gates.map gateCost).sum

theorem run_commonDenominator (gates : List Gate) (rows : List Row) (B : ℕ)
    (h : CommonDenominatorBound (coordinateValue rows) B) :
    CommonDenominatorBound (coordinateValue (run gates rows)) (B+gatesBudget gates) := by
  induction gates generalizing rows B with
  | nil => simpa only [run,FoldMachine.fold_nil,gatesBudget,List.map_nil,List.sum_nil,Nat.add_zero] using h
  | cons g gates ih =>
    have hb:=ih (step (g,rows)) (B+gateCost g) (step_commonDenominator g rows B h)
    simpa only [run,FoldMachine.fold_cons,gatesBudget,List.map_cons,List.sum_cons,Nat.add_assoc] using hb

end ImpDichotomy.Complexity.HomogeneousCircuitMachine

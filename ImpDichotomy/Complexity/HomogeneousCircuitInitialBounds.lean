import ImpDichotomy.Complexity.HomogeneousCircuitCoding
import ImpDichotomy.Complexity.BinaryRationalRowBounds
import ImpDichotomy.Reduction.Homogeneous.CircuitBitBounds

/-! # Input-derived common denominators for arbitrary binary circuit data -/

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

open Reduction.Homogeneous

def coefficientCost (c : RationalCoefficient) : ℕ := c.value.num.natAbs.size+c.value.den.size+1

def coefficientBudget (xs : List RationalCoefficient) : ℕ := (xs.map coefficientCost).sum

def seededValues (xs : List RationalCoefficient) : Unit ⊕ ℕ → ℚ :=
  Sum.elim (fun _ => 1) (fun i => (IndexedPolynomialMachine.lookupValue (i,xs)).value)

theorem seeded_commonDenominator (xs : List RationalCoefficient) :
    CommonDenominatorBound (seededValues xs) (coefficientBudget xs) := by
  induction xs with
  | nil =>
    refine ⟨1,by decide,by decide,Sum.elim (fun _ => 1) (fun _ => 0),?_,?_⟩
    · rintro (u | i) <;> simp [coefficientBudget]
    · rintro (u | i) <;> simp [seededValues,IndexedPolynomialMachine.lookupValue,RationalCoefficient.value_rawZero]
  | cons c xs ih =>
    let f : Unit ⊕ ℕ → (Unit ⊕ ℕ) ⊕ Unit := Sum.elim (fun _ => .inl (.inl ()))
      (fun i => match i with | 0 => .inr () | j+1 => .inl (.inr j))
    have h := (ih.scale_append c.value (.inl ())).comp f
    have heq : seededValues (c::xs)=
        (Sum.elim (seededValues xs) (fun _ : Unit => c.value*seededValues xs (.inl ()))) ∘ f := by
      funext ref
      cases ref with
      | inl u => simp [seededValues,f]
      | inr i => cases i <;> simp [seededValues,f,IndexedPolynomialMachine.lookupValue]
    rw [heq]
    simpa only [coefficientBudget,List.map_cons,List.sum_cons,coefficientCost,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem commonDenominator_of_list_values {J : Type} (xs : List RationalCoefficient) (v : J → ℚ)
    (hv : ∀ j,v j=0 ∨ ∃ c∈xs,v j=c.value) : CommonDenominatorBound v (coefficientBudget xs) := by
  classical
  have hindex : ∀ j,∃ i : Unit ⊕ ℕ,v j=seededValues xs i := by
    intro j
    rcases hv j with hz | ⟨c,hc,heq⟩
    · refine ⟨.inr xs.length,?_⟩
      simp [seededValues,IndexedPolynomialMachine.lookupValue,hz]
    · obtain ⟨i,hi,he⟩:=List.getElem_of_mem hc
      refine ⟨.inr i,?_⟩
      rw [heq]
      simp only [seededValues,Sum.elim_inr,IndexedPolynomialMachine.lookupValue,List.getElem?_eq_getElem hi,he,Option.getD_some]
  choose f hf using hindex
  exact ((seeded_commonDenominator xs).comp f).congr hf

def coordinateValue (rows : List Row) (p : ℕ × ℕ) : ℚ :=
  (IndexedPolynomialMachine.lookupValue (p.2,lookupRow (rows,p.1))).value

theorem coordinateValue_zero_or_mem (rows : List Row) (p : ℕ × ℕ) :
    coordinateValue rows p=0 ∨ ∃ c∈rows.flatten,coordinateValue rows p=c.value := by
  unfold coordinateValue lookupRow
  cases hr : rows[p.1]? with
  | none => simp [IndexedPolynomialMachine.lookupValue,RationalCoefficient.value_rawZero]
  | some row =>
    simp only [Option.getD_some]
    cases hc : row[p.2]? with
    | none => simp [IndexedPolynomialMachine.lookupValue,hc,RationalCoefficient.value_rawZero]
    | some c =>
      right
      refine ⟨c,List.mem_flatten.mpr ⟨row,List.mem_of_getElem? hr,List.mem_of_getElem? hc⟩,?_⟩
      simp only [IndexedPolynomialMachine.lookupValue,hc,Option.getD_some]

theorem initial_commonDenominator (rows : List Row) :
    CommonDenominatorBound (coordinateValue rows) (coefficientBudget rows.flatten) :=
  commonDenominator_of_list_values rows.flatten _ (coordinateValue_zero_or_mem rows)

theorem coefficientCost_le_encode (c : RationalCoefficient) :
    coefficientCost c≤(RawFractionMachine.encode c).length := by
  have hn:=Nat.size_le_size (RationalRowMachine.value_num_abs_le c)
  have hd:=Nat.size_le_size (RationalRowMachine.value_den_le c)
  rw [RawFractionMachine.encode_length]
  unfold coefficientCost
  omega

theorem coefficientBudget_append (a b : List RationalCoefficient) :
    coefficientBudget (a++b)=coefficientBudget a+coefficientBudget b := by
  simp only [coefficientBudget,List.map_append,List.sum_append]

theorem coefficientBudget_le_rowEncoding (row : Row) :
    coefficientBudget row≤(rowEncoding.encode row).length := by
  induction row with
  | nil => rfl
  | cons c row ih =>
    change coefficientCost c+coefficientBudget row≤_
    change coefficientCost c+coefficientBudget row≤
      (FoldMachine.encodeList RawFractionMachine.encoding (c::row)).length
    rw [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    have hc:=coefficientCost_le_encode c
    change coefficientCost c≤(RawFractionMachine.encoding.encode c).length at hc
    change coefficientBudget row≤(FoldMachine.encodeList RawFractionMachine.encoding row).length at ih
    omega

theorem coefficientBudget_le_rowsEncoding (rows : List Row) :
    coefficientBudget rows.flatten≤(rowsEncoding.encode rows).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.flatten_cons,coefficientBudget_append]
    change _≤(FoldMachine.encodeList rowEncoding (row::rows)).length
    rw [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    have hr:=coefficientBudget_le_rowEncoding row
    change coefficientBudget rows.flatten≤(FoldMachine.encodeList rowEncoding rows).length at ih
    omega

end ImpDichotomy.Complexity.HomogeneousCircuitMachine

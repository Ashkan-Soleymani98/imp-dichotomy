import ImpDichotomy.Complexity.HomogeneousCircuitStepBounds

/-! # Array shape and normalization invariants of the actual circuit traversal -/

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

open Reduction.Homogeneous

def WidthBound (rows : List Row) (width : ℕ) : Prop := ∀ row∈rows,row.length≤width

theorem lookupRow_length_le (rows : List Row) (i W : ℕ) (hw : WidthBound rows W) :
    (lookupRow (rows,i)).length≤W := by
  unfold lookupRow
  cases hi : rows[i]? with
  | none => simp
  | some row => exact hw row (List.mem_of_getElem? hi)

theorem evaluateGate_length_le (g : Gate) (rows : List Row) (W : ℕ) (hw : WidthBound rows W) :
    (evaluateGate (g,rows)).length≤W := by
  have hf:=lookupRow_length_le rows g.2.2.1 W hw
  unfold evaluateGate
  split <;> simpa only [RationalRowMachine.scale,List.length_map,addRows_length,firstRow] using hf

theorem step_widthBound (g : Gate) (rows : List Row) (W : ℕ) (hw : WidthBound rows W) :
    WidthBound (step (g,rows)) W := by
  intro row hr
  rcases List.mem_append.mp hr with ho | hn
  · exact hw row ho
  · have he:=List.mem_singleton.mp hn
    subst row
    exact evaluateGate_length_le g rows W hw

theorem run_widthBound (gates : List Gate) (rows : List Row) (W : ℕ) (hw : WidthBound rows W) :
    WidthBound (run gates rows) W := by
  induction gates generalizing rows with
  | nil => exact hw
  | cons g gates ih => exact ih (step (g,rows)) (step_widthBound g rows W hw)

def Canonical (c : RationalCoefficient) : Prop := c=RationalCoefficient.ofRat c.value

theorem addEntry_canonical (pair : RationalCoefficient × (ℕ × Row)) : Canonical (addEntry pair) := by
  simp only [Canonical,addEntry,NormalizedFractionMachine.add,NormalizedFractionMachine.normalize,
    RationalCoefficient.value_ofRat]

theorem evaluateGate_coefficientCanonical (g : Gate) (rows : List Row) (c : RationalCoefficient)
    (hc : c∈evaluateGate (g,rows)) : Canonical c := by
  unfold evaluateGate at hc
  split at hc
  · obtain ⟨a,ha,he⟩:=List.mem_map.mp hc
    subst c
    simp only [Canonical,NormalizedFractionMachine.mul,NormalizedFractionMachine.normalize,
      RationalCoefficient.value_ofRat]
  · have hmap (xs : Row) (start : ℕ) :
        ∀ c∈IndexedContextMapMachine.mapFrom addEntry (secondRow (g,rows)) start xs,Canonical c := by
      induction xs generalizing start with
      | nil => intro c hc; exact False.elim (List.not_mem_nil hc)
      | cons a xs ih =>
        intro c hc
        rcases List.mem_cons.mp hc with he | hr
        · subst c
          exact addEntry_canonical _
        · exact ih (start+1) c hr
    exact hmap (firstRow (g,rows)) 0 c hc

def OriginalOrCanonical (original rows : List Row) : Prop :=
  ∀ c∈rows.flatten,c∈original.flatten ∨ Canonical c

theorem step_originalOrCanonical (original rows : List Row) (g : Gate)
    (h : OriginalOrCanonical original rows) : OriginalOrCanonical original (step (g,rows)) := by
  intro c hc
  rw [step,List.flatten_append,List.flatten_singleton] at hc
  rcases List.mem_append.mp hc with ho | hn
  · exact h c ho
  · exact Or.inr (evaluateGate_coefficientCanonical g rows c hn)

theorem run_originalOrCanonical (gates : List Gate) (original : List Row) :
    OriginalOrCanonical original (run gates original) := by
  have hrun (gates : List Gate) (rows : List Row) (h : OriginalOrCanonical original rows) :
      OriginalOrCanonical original (run gates rows) := by
    induction gates generalizing rows with
    | nil => exact h
    | cons g gates ih => exact ih (step (g,rows)) (step_originalOrCanonical original rows g h)
  exact hrun gates original (fun _ hc => Or.inl hc)

theorem encoded_coefficient_le_rows (rows : List Row) (c : RationalCoefficient) (hc : c∈rows.flatten) :
    (RawFractionMachine.encode c).length≤(rowsEncoding.encode rows).length := by
  obtain ⟨row,hr,hcr⟩:=List.mem_flatten.mp hc
  exact (FoldMachine.item_length_le_encodeList_length RawFractionMachine.encoding row c hcr).trans
    (FoldMachine.item_length_le_encodeList_length rowEncoding rows row hr)

theorem coordinateValue_at_member (rows : List Row) (c : RationalCoefficient) (hc : c∈rows.flatten) :
    ∃ p,coordinateValue rows p=c.value := by
  obtain ⟨row,hr,hcr⟩:=List.mem_flatten.mp hc
  obtain ⟨r,hrb,hre⟩:=List.getElem_of_mem hr
  obtain ⟨i,hib,hie⟩:=List.getElem_of_mem hcr
  refine ⟨(r,i),?_⟩
  simp only [coordinateValue,lookupRow,List.getElem?_eq_getElem hrb,hre,Option.getD_some,
    IndexedPolynomialMachine.lookupValue,List.getElem?_eq_getElem hib,hie]

theorem run_coefficient_encoded_length (gates : List Gate) (original : List Row)
    (c : RationalCoefficient) (hc : c∈(run gates original).flatten) :
    (RawFractionMachine.encode c).length≤(rowsEncoding.encode original).length+
      2*(coefficientBudget original.flatten+gatesBudget gates)+4 := by
  rcases run_originalOrCanonical gates original c hc with ho | hcan
  · exact (encoded_coefficient_le_rows original c ho).trans (by omega)
  · obtain ⟨p,hp⟩:=coordinateValue_at_member (run gates original) c hc
    have hb:=(run_commonDenominator gates original _ (initial_commonDenominator original)).canonical_encoded_length p
    rw [hp,←hcan] at hb
    exact hb.trans (by omega)

theorem encodeList_length_le {A : Type} (e : Computability.FinEncoding A) (xs : List A) (bound : ℕ)
    (h : ∀ x∈xs,(e.encode x).length≤bound) :
    (FoldMachine.encodeList e xs).length≤xs.length*(bound+1) := by
  induction xs with
  | nil => simp only [FoldMachine.encodeList_nil,List.length_nil,Nat.zero_mul,le_rfl]
  | cons x xs ih =>
    have hx:=h x List.mem_cons_self
    have ht:=ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    rw [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem run_encoded_length_le (gates : List Gate) (original : List Row) (W : ℕ)
    (hw : WidthBound original W) :
    (rowsEncoding.encode (run gates original)).length≤(original.length+gates.length)*
      (W*((rowsEncoding.encode original).length+2*(coefficientBudget original.flatten+gatesBudget gates)+5)+1) := by
  have hb:=run_widthBound gates original W hw
  have hs:=encodeList_length_le rowEncoding (run gates original)
    (W*((rowsEncoding.encode original).length+2*(coefficientBudget original.flatten+gatesBudget gates)+5)) (by
      intro row hr
      have he:=encodeList_length_le RawFractionMachine.encoding row
        ((rowsEncoding.encode original).length+2*(coefficientBudget original.flatten+gatesBudget gates)+4) (by
          intro c hc
          exact run_coefficient_encoded_length gates original c (List.mem_flatten.mpr ⟨row,hr,hc⟩))
      exact he.trans (Nat.mul_le_mul_right _ (hb row hr)))
  simpa only [run_length] using hs

end ImpDichotomy.Complexity.HomogeneousCircuitMachine

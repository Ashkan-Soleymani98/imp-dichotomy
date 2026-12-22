import ImpDichotomy.LinearAlgebra.Elimination

/-!
# Echelon invariants and executable rational rank

The elimination program retains strictly increasing normalized pivots. These
rows are linearly independent, and its list length is the exact rational rank.
This file establishes correctness, not polynomial bit complexity.
-/

namespace ImpDichotomy.LinearAlgebra

def Echelon {n : ℕ} (bs : List (PivotRow n)) : Prop :=
  bs.Pairwise (fun b c => b.pivot < c.pivot)

@[simp]
theorem insertRow_zero {n : ℕ} (bs : List (PivotRow n)) : insertRow bs 0 = bs := by
  rw [insertRow, dif_pos rfl]

theorem insertRow_nil {n : ℕ} (r : Row n) (hr : r ≠ 0) :
    insertRow [] r = [normalizeRow r hr] := by
  rw [insertRow, dif_neg hr]

theorem insertRow_cons_before {n : ℕ} (b : PivotRow n) (bs : List (PivotRow n))
    (r : Row n) (hr : r ≠ 0) (hlt : (normalizeRow r hr).pivot < b.pivot) :
    insertRow (b :: bs) r = normalizeRow r hr :: b :: bs := by
  rw [insertRow, dif_neg hr]
  exact if_pos hlt

theorem insertRow_cons_after {n : ℕ} (b : PivotRow n) (bs : List (PivotRow n))
    (r : Row n) (hr : r ≠ 0) (hlt : ¬ (normalizeRow r hr).pivot < b.pivot) :
    insertRow (b :: bs) r = b :: insertRow bs (cancelPivot b r) := by
  rw [insertRow, dif_neg hr]
  exact if_neg hlt

theorem row_zero_before_normalize {n : ℕ} (r : Row n) (hr : r ≠ 0)
    (j : Fin n) (hj : j < (normalizeRow r hr).pivot) : r j = 0 := by
  have h := (normalizeRow r hr).zero_before j hj
  change (r (normalizeRow r hr).pivot)⁻¹ * r j = 0 at h
  exact (mul_eq_zero.mp h).resolve_left
    (inv_ne_zero (normalizeRow_pivot_ne_zero r hr))

theorem normalizeRow_pivot_gt {n : ℕ} (q : Fin n) (r : Row n) (hr : r ≠ 0)
    (hz : ∀ j : Fin n, j ≤ q → r j = 0) : q < (normalizeRow r hr).pivot := by
  by_contra h
  exact normalizeRow_pivot_ne_zero r hr (hz _ (le_of_not_gt h))

/-- Insertion preserves a strict lower bound on all pivots when its input is
zero up to that bound. -/
theorem insertRow_pivots_above {n : ℕ} (q : Fin n) (bs : List (PivotRow n)) (r : Row n)
    (hbs : ∀ b ∈ bs, q < b.pivot) (hz : ∀ j : Fin n, j ≤ q → r j = 0) :
    ∀ b ∈ insertRow bs r, q < b.pivot := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · subst r
      simp
    · rw [insertRow_nil r hr]
      intro b hb
      have heq : b = normalizeRow r hr := List.mem_singleton.mp hb
      subst b
      exact normalizeRow_pivot_gt q r hr hz
  | cons b bs ih =>
    by_cases hr : r = 0
    · subst r
      simpa only [insertRow_zero] using hbs
    · by_cases hlt : (normalizeRow r hr).pivot < b.pivot
      · rw [insertRow_cons_before b bs r hr hlt]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact normalizeRow_pivot_gt q r hr hz
        · exact hbs c hc
      · rw [insertRow_cons_after b bs r hr hlt]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hbs c (List.mem_cons_self)
        · apply ih (cancelPivot b r) (fun a ha => hbs a (List.mem_cons_of_mem b ha)) ?_ c hc
          intro j hj
          have hjb : j < b.pivot := hj.trans_lt (hbs b List.mem_cons_self)
          simp only [cancelPivot, Pi.sub_apply, Pi.smul_apply, hz j hj,
            b.zero_before j hjb, smul_zero, sub_zero]

theorem insertRow_echelon {n : ℕ} (bs : List (PivotRow n)) (r : Row n)
    (hbs : Echelon bs) : Echelon (insertRow bs r) := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · subst r; simp [Echelon]
    · rw [insertRow_nil r hr]
      simp [Echelon]
  | cons b bs ih =>
    have hhead : ∀ c ∈ bs, b.pivot < c.pivot := (List.pairwise_cons.mp hbs).1
    have htail : Echelon bs := (List.pairwise_cons.mp hbs).2
    by_cases hr : r = 0
    · subst r; simpa only [insertRow_zero] using hbs
    · by_cases hlt : (normalizeRow r hr).pivot < b.pivot
      · rw [insertRow_cons_before b bs r hr hlt]
        apply List.pairwise_cons.mpr
        refine ⟨?_, hbs⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hlt
        · exact hlt.trans (hhead c hc)
      · rw [insertRow_cons_after b bs r hr hlt]
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih (cancelPivot b r) htail⟩
        apply insertRow_pivots_above b.pivot bs (cancelPivot b r) hhead
        apply cancelPivot_before b r
        intro j hj
        exact row_zero_before_normalize r hr j (hj.trans_le (le_of_not_gt hlt))

theorem insertRow_length_le {n : ℕ} (bs : List (PivotRow n)) (r : Row n) :
    (insertRow bs r).length ≤ bs.length + 1 := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · subst r; simp
    · rw [insertRow_nil r hr]
      simp
  | cons b bs ih =>
    by_cases hr : r = 0
    · subst r; simp
    · by_cases hlt : (normalizeRow r hr).pivot < b.pivot
      · rw [insertRow_cons_before b bs r hr hlt]
        simp
      · rw [insertRow_cons_after b bs r hr hlt]
        simpa only [List.length_cons, Nat.add_le_add_iff_right] using ih (cancelPivot b r)

theorem echelon_pivot_strictMono {n : ℕ} {bs : List (PivotRow n)} (hbs : Echelon bs) :
    StrictMono (fun i : Fin bs.length => (bs.get i).pivot) := by
  intro i j hij
  exact List.pairwise_iff_get.mp hbs i j hij

/-- Pivot-column restriction of an echelon family is triangular with diagonal one. -/
theorem echelon_linearIndependent {n : ℕ} {bs : List (PivotRow n)} (hbs : Echelon bs) :
    LinearIndependent ℚ (fun i : Fin bs.length => (bs.get i).row) := by
  let f : Row n →ₗ[ℚ] (Fin bs.length → ℚ) :=
    LinearMap.pi (fun j => LinearMap.proj (bs.get j).pivot)
  let M : Matrix (Fin bs.length) (Fin bs.length) ℚ :=
    fun i j => (bs.get i).row (bs.get j).pivot
  have htri : M.BlockTriangular id := by
    intro i j hij
    exact (bs.get i).zero_before (bs.get j).pivot
      (echelon_pivot_strictMono hbs hij)
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_eq_one (fun i hi => (bs.get i).pivot_one)
  have hind : LinearIndependent ℚ (fun i => M i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (hdet ▸ one_ne_zero)
  exact LinearIndependent.of_comp f hind

theorem echelon_length_le {n : ℕ} {bs : List (PivotRow n)} (hbs : Echelon bs) :
    bs.length ≤ n := by
  have h := (echelon_linearIndependent hbs).fintype_card_le_finrank
  simpa using h

theorem pivotSpan_eq_span_range {n : ℕ} (bs : List (PivotRow n)) :
    pivotSpan bs = Submodule.span ℚ
      (Set.range (fun i : Fin bs.length => (bs.get i).row)) := by
  apply congrArg (Submodule.span ℚ)
  ext r
  constructor
  · intro hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    exact ⟨i, congrArg PivotRow.row hi⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨bs.get i, List.get_mem bs i, rfl⟩

theorem finrank_pivotSpan {n : ℕ} {bs : List (PivotRow n)} (hbs : Echelon bs) :
    Module.finrank ℚ (pivotSpan bs) = bs.length := by
  rw [pivotSpan_eq_span_range, finrank_span_eq_card (echelon_linearIndependent hbs)]
  simp

/-- Executable row reduction by structural recursion on the input rows. -/
def rowReduce {n : ℕ} : List (Row n) → List (PivotRow n)
  | [] => []
  | r :: rs => insertRow (rowReduce rs) r

theorem rowReduce_echelon {n : ℕ} (rows : List (Row n)) : Echelon (rowReduce rows) := by
  induction rows with
  | nil => simp [rowReduce, Echelon]
  | cons r rs ih => exact insertRow_echelon _ r ih

theorem rowReduce_span {n : ℕ} (rows : List (Row n)) :
    pivotSpan (rowReduce rows) = rowSpan rows := by
  induction rows with
  | nil => simp [rowReduce]
  | cons r rs ih => rw [rowReduce, insertRow_span, ih, rowSpan_cons]

def rankRows {n : ℕ} (rows : List (Row n)) : ℕ := (rowReduce rows).length

theorem rankRows_eq_finrank {n : ℕ} (rows : List (Row n)) :
    rankRows rows = Module.finrank ℚ (rowSpan rows) := by
  rw [← rowReduce_span, finrank_pivotSpan (rowReduce_echelon rows)]
  rfl

theorem rankRows_le {n : ℕ} (rows : List (Row n)) : rankRows rows ≤ n :=
  echelon_length_le (rowReduce_echelon rows)

theorem rankRows_le_length {n : ℕ} (rows : List (Row n)) : rankRows rows ≤ rows.length := by
  induction rows with
  | nil => simp [rankRows, rowReduce]
  | cons r rs ih =>
    exact (insertRow_length_le (rowReduce rs) r).trans (Nat.add_le_add_right ih 1)

theorem mem_rowSpan_iff_rankRows_eq {n : ℕ} (rows : List (Row n)) (r : Row n) :
    r ∈ rowSpan rows ↔ rankRows (r :: rows) = rankRows rows := by
  rw [rankRows_eq_finrank, rankRows_eq_finrank]
  constructor
  · intro hr
    have hle : Submodule.span ℚ {r} ≤ rowSpan rows :=
      (Submodule.span_singleton_le_iff_mem r (rowSpan rows)).mpr hr
    rw [rowSpan_cons, sup_eq_right.mpr hle]
  · intro heq
    have hle : rowSpan rows ≤ rowSpan (r :: rows) := by
      rw [rowSpan_cons]
      exact le_sup_right
    have hspaces : rowSpan rows = rowSpan (r :: rows) :=
      Submodule.eq_of_le_of_finrank_eq hle heq.symm
    rw [hspaces]
    exact row_mem_rowSpan (List.mem_cons_self)

def rowSpanCheck {n : ℕ} (rows : List (Row n)) (r : Row n) : Bool :=
  decide (rankRows (r :: rows) = rankRows rows)

theorem rowSpanCheck_eq_true_iff {n : ℕ} (rows : List (Row n)) (r : Row n) :
    rowSpanCheck rows r = true ↔ r ∈ rowSpan rows := by
  rw [rowSpanCheck, decide_eq_true_eq, mem_rowSpan_iff_rankRows_eq]

end ImpDichotomy.LinearAlgebra

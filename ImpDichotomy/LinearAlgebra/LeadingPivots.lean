import ImpDichotomy.LinearAlgebra.Echelon

/-! # Exact leading-coordinate set of an echelon row span

Every nonzero vector in the row span has its first nonzero coordinate at an
existing pivot, and every pivot occurs. This is the linear-algebra part of
the first equality in paper Lemma 7.1.
-/

namespace ImpDichotomy.LinearAlgebra

variable {n : ℕ}

theorem normalizeRow_pivot_eq_of_first (r : Row n) (hr : r ≠ 0) (p : Fin n)
    (hp : r p ≠ 0) (hz : ∀ j < p, r j = 0) : (normalizeRow r hr).pivot = p := by
  apply le_antisymm
  · by_contra h
    have hlt : p < (normalizeRow r hr).pivot := lt_of_not_ge h
    exact hp (row_zero_before_normalize r hr p hlt)
  · by_contra h
    have hlt : (normalizeRow r hr).pivot < p := lt_of_not_ge h
    exact normalizeRow_pivot_ne_zero r hr (hz _ hlt)

theorem zero_at_of_mem_pivotSpan (bs : List (PivotRow n)) (r : Row n) (hr : r ∈ pivotSpan bs)
    (j : Fin n) (hz : ∀ b ∈ bs, b.row j = 0) : r j = 0 := by
  have hle : pivotSpan bs ≤ LinearMap.ker (LinearMap.proj j : Row n →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact hz b hb
  exact hle hr

theorem leading_pivot_of_mem_span (bs : List (PivotRow n)) (hbs : Echelon bs)
    (r : Row n) (hr : r ∈ pivotSpan bs) (hne : r ≠ 0) :
    ∃ b ∈ bs, (normalizeRow r hne).pivot = b.pivot := by
  induction bs generalizing r with
  | nil =>
    have hzero : r = 0 := by simpa only [pivotSpan_nil, Submodule.mem_bot] using hr
    exact False.elim (hne hzero)
  | cons b bs ih =>
    have hhead := (List.pairwise_cons.mp hbs).1
    have htail := (List.pairwise_cons.mp hbs).2
    rw [pivotSpan_cons] at hr
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hr
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_cases ha : a = 0
    · have hrTail : r ∈ pivotSpan bs := by
        rw [← huv]
        simpa only [ha, zero_smul, zero_add] using hv
      obtain ⟨c,hc,hpivot⟩ := ih htail r hrTail hne
      exact ⟨c,List.mem_cons_of_mem b hc,hpivot⟩
    · have hvzero (j : Fin n) (hj : j ≤ b.pivot) : v j = 0 :=
        zero_at_of_mem_pivotSpan bs v hv j (fun c hc => c.zero_before j (hj.trans_lt (hhead c hc)))
      have hp : r b.pivot = a := by
        rw [← huv]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b.pivot_one, mul_one, hvzero _ le_rfl, add_zero]
      have hz (j : Fin n) (hj : j < b.pivot) : r j = 0 := by
        rw [← huv]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b.zero_before j hj, mul_zero, hvzero j hj.le, add_zero]
      exact ⟨b,List.mem_cons_self,normalizeRow_pivot_eq_of_first r hne b.pivot (by rw [hp]; exact ha) hz⟩

theorem PivotRow.ne_zero (b : PivotRow n) : b.row ≠ 0 := by
  intro h
  have hp := congrFun h b.pivot
  rw [b.pivot_one] at hp
  exact one_ne_zero hp

theorem normalizeRow_pivotRow (b : PivotRow n) : (normalizeRow b.row b.ne_zero).pivot = b.pivot :=
  normalizeRow_pivot_eq_of_first b.row b.ne_zero b.pivot (by rw [b.pivot_one]; exact one_ne_zero) b.zero_before

theorem pivot_iff_leading_coordinate (bs : List (PivotRow n)) (hbs : Echelon bs) (p : Fin n) :
    (∃ b ∈ bs, b.pivot = p) ↔
      ∃ (r : Row n) (hr : r ≠ 0), r ∈ pivotSpan bs ∧ (normalizeRow r hr).pivot = p := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨b.row,b.ne_zero,?_,normalizeRow_pivotRow b⟩
    exact row_mem_rowSpan (List.mem_map.mpr ⟨b,hb,rfl⟩)
  · rintro ⟨r,hne,hr,hp⟩
    obtain ⟨b,hb,hpivot⟩ := leading_pivot_of_mem_span bs hbs r hr hne
    exact ⟨b,hb,hpivot.symm.trans hp⟩

end ImpDichotomy.LinearAlgebra

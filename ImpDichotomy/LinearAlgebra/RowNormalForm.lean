import ImpDichotomy.LinearAlgebra.ReducedEchelon

/-! # Simultaneous normal forms for a reduced echelon row space

Every coefficient multiplying a reduced row is read from the original
query.  This is one simultaneous linear projection, with no iteration of
intermediate polynomial coefficients.
-/

namespace ImpDichotomy.LinearAlgebra

variable {n : ℕ}

def pivotCombination (bs : List (PivotRow n)) (q : Row n) : Row n :=
  (bs.map (fun b => q b.pivot • b.row)).sum

def rowNormalForm (bs : List (PivotRow n)) (q : Row n) : Row n :=
  q-pivotCombination bs q

theorem pivotCombination_apply (bs : List (PivotRow n)) (q : Row n) (j : Fin n) :
    pivotCombination bs q j=(bs.map (fun b => q b.pivot*b.row j)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change q b.pivot*b.row j+pivotCombination bs q j=
      q b.pivot*b.row j+(bs.map (fun b => q b.pivot*b.row j)).sum
    rw [ih]

theorem rowNormalForm_apply (bs : List (PivotRow n)) (q : Row n) (j : Fin n) :
    rowNormalForm bs q j=q j-(bs.map (fun b => q b.pivot*b.row j)).sum := by
  change q j-pivotCombination bs q j=_
  rw [pivotCombination_apply]

theorem pivotCombination_mem_span (bs : List (PivotRow n)) (q : Row n) :
    pivotCombination bs q ∈ pivotSpan bs := by
  induction bs with
  | nil => simp [pivotCombination]
  | cons b bs ih =>
    change q b.pivot • b.row+pivotCombination bs q ∈ pivotSpan (b::bs)
    rw [pivotSpan_cons]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
      (Submodule.mem_sup_right ih)

theorem sub_rowNormalForm_mem_span (bs : List (PivotRow n)) (q : Row n) :
    q-rowNormalForm bs q ∈ pivotSpan bs := by
  simpa only [rowNormalForm,sub_sub_cancel] using pivotCombination_mem_span bs q

theorem Reduced.tail {b : PivotRow n} {bs : List (PivotRow n)}
    (h : Reduced (b::bs)) : Reduced bs :=
  ⟨(List.pairwise_cons.mp h.1).2,
    fun c hc e he => h.2 c (List.mem_cons_of_mem b hc) e (List.mem_cons_of_mem b he)⟩

theorem pivotCombination_at_pivot (bs : List (PivotRow n)) (hbs : Reduced bs)
    (q : Row n) (b : PivotRow n) (hb : b∈bs) :
    pivotCombination bs q b.pivot=q b.pivot := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    have hhead := (List.pairwise_cons.mp hbs.1).1
    change (q c.pivot • c.row+pivotCombination bs q) b.pivot=q b.pivot
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      have hz : pivotCombination bs q c.pivot=0 :=
        zero_at_of_mem_pivotSpan bs _ (pivotCombination_mem_span bs q) c.pivot
          (fun b hb => b.zero_before c.pivot (hhead b hb))
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,c.pivot_one,mul_one,hz,add_zero]
    · have hne : c.pivot≠b.pivot := ne_of_lt (hhead b hb)
      have hc : c.row b.pivot=0 := by
        rw [hbs.2 c List.mem_cons_self b (List.mem_cons_of_mem c hb),if_neg hne]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc,mul_zero,zero_add]
      exact ih hbs.tail hb

theorem rowNormalForm_at_pivot (bs : List (PivotRow n)) (hbs : Reduced bs)
    (q : Row n) (b : PivotRow n) (hb : b∈bs) : rowNormalForm bs q b.pivot=0 := by
  simp only [rowNormalForm,Pi.sub_apply,pivotCombination_at_pivot bs hbs q b hb,sub_self]

theorem eq_zero_of_mem_span_zero_pivots (bs : List (PivotRow n)) (hbs : Echelon bs)
    (q : Row n) (hq : q∈pivotSpan bs) (hz : ∀ b∈bs,q b.pivot=0) : q=0 := by
  by_contra hne
  obtain ⟨b,hb,heq⟩ := leading_pivot_of_mem_span bs hbs q hq hne
  have hnz := normalizeRow_pivot_ne_zero q hne
  rw [heq,hz b hb] at hnz
  exact hnz rfl

theorem rowNormalForm_unique (bs : List (PivotRow n)) (hbs : Reduced bs)
    (q r : Row n) (hqr : q-r∈pivotSpan bs) (hr : ∀ b∈bs,r b.pivot=0) :
    r=rowNormalForm bs q := by
  have hdiff : r-rowNormalForm bs q∈pivotSpan bs := by
    have h := (pivotSpan bs).sub_mem (sub_rowNormalForm_mem_span bs q) hqr
    convert h using 1
    abel
  have hz : r-rowNormalForm bs q=0 := eq_zero_of_mem_span_zero_pivots bs hbs.1 _ hdiff (by
    intro b hb
    simp only [Pi.sub_apply,hr b hb,rowNormalForm_at_pivot bs hbs q b hb,sub_self])
  exact sub_eq_zero.mp hz

theorem rowNormalForm_eq_zero_iff (bs : List (PivotRow n)) (hbs : Reduced bs) (q : Row n) :
    rowNormalForm bs q=0 ↔ q∈pivotSpan bs := by
  constructor
  · intro h
    simpa only [h,sub_zero] using sub_rowNormalForm_mem_span bs q
  · intro h
    exact (rowNormalForm_unique bs hbs q 0 (by simpa only [sub_zero] using h) (by simp)).symm

theorem rowNormalForm_eq_iff (bs : List (PivotRow n)) (hbs : Reduced bs) (q r : Row n) :
    rowNormalForm bs q=rowNormalForm bs r ↔ q-r∈pivotSpan bs := by
  constructor
  · intro h
    have hq := sub_rowNormalForm_mem_span bs q
    have hr := sub_rowNormalForm_mem_span bs r
    have hh := (pivotSpan bs).sub_mem hq hr
    rw [h] at hh
    convert hh using 1
    abel
  · intro h
    apply Eq.symm
    apply rowNormalForm_unique bs hbs q (rowNormalForm bs r)
    · have hh := (pivotSpan bs).add_mem h (sub_rowNormalForm_mem_span bs r)
      convert hh using 1
      abel
    · exact rowNormalForm_at_pivot bs hbs r

theorem rowNormalForm_idempotent (bs : List (PivotRow n)) (hbs : Reduced bs) (q : Row n) :
    rowNormalForm bs (rowNormalForm bs q)=rowNormalForm bs q := by
  exact (rowNormalForm_unique bs hbs (rowNormalForm bs q) (rowNormalForm bs q)
    (by simp) (rowNormalForm_at_pivot bs hbs q)).symm

end ImpDichotomy.LinearAlgebra

import ImpDichotomy.LinearAlgebra.KernelBasis
import ImpDichotomy.LinearAlgebra.LeadingPivots

/-! # Reduced echelon rows from the checked kernel projection

If P projects onto the common kernel, the p-th row of I-P is a row-space
functional. At echelon pivots it has the identity matrix. This computes the
same reduced rows as backward elimination, while reusing the already checked
kernel-projection algorithm and its binary bounds.
-/

namespace ImpDichotomy.LinearAlgebra

variable {n : ℕ}

theorem kernelProjection_kills_pivot_unit (bs : List (PivotRow n)) (hbs : Echelon bs)
    (b : PivotRow n) (hb : b ∈ bs) : kernelProjection bs (Pi.single b.pivot 1) = 0 := by
  induction bs generalizing b with
  | nil => simp at hb
  | cons c bs ih =>
    have hhead := (List.pairwise_cons.mp hbs).1
    have htail := (List.pairwise_cons.mp hbs).2
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      have hfix : kernelProjection bs (Pi.single c.pivot 1) = Pi.single c.pivot 1 := by
        apply kernelProjection_fixes
        intro b hb
        simpa only [rowDot, dotProduct_single_one] using b.zero_before c.pivot (hhead b hb)
      rw [kernelProjection, LinearMap.comp_apply, hfix, clearEquation_apply]
      simp only [rowDot, dotProduct_single_one, c.pivot_one, one_smul, sub_self]
    · rw [kernelProjection, LinearMap.comp_apply, ih htail b hb, map_zero]

def reducedFunctional (bs : List (PivotRow n)) (p : Fin n) : Row n →ₗ[ℚ] ℚ :=
  (LinearMap.proj p : Row n →ₗ[ℚ] ℚ) - (LinearMap.proj p).comp (kernelProjection bs)

def reducedRow (bs : List (PivotRow n)) (p : Fin n) : Row n :=
  fun j => reducedFunctional bs p (Pi.single j 1)

theorem rowDot_reducedRow (bs : List (PivotRow n)) (p : Fin n) (v : Row n) :
    rowDot (reducedRow bs p) v = v p - kernelProjection bs v p := by
  have hv : (∑ i : Fin n, v i • (Pi.single i 1 : Row n)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    rowDot (reducedRow bs p) v = ∑ i : Fin n, v i * reducedFunctional bs p (Pi.single i 1) := by
      simp only [rowDot, dotProduct, reducedRow, mul_comm]
    _ = reducedFunctional bs p (∑ i : Fin n, v i • (Pi.single i 1 : Row n)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = reducedFunctional bs p v := congrArg _ hv
    _ = _ := rfl

theorem reducedRow_at_pivot (bs : List (PivotRow n)) (hbs : Echelon bs) (p : Fin n)
    (b : PivotRow n) (hb : b ∈ bs) : reducedRow bs p b.pivot = if b.pivot = p then 1 else 0 := by
  simp only [reducedRow, reducedFunctional, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [kernelProjection_kills_pivot_unit bs hbs b hb]
  simp only [Pi.zero_apply, sub_zero, Pi.single_apply, eq_comm]

theorem reducedRow_mem_span (bs : List (PivotRow n)) (p : Fin n) : reducedRow bs p ∈ pivotSpan bs := by
  apply (mem_rowSpan_iff_annihilates_commonKernel (pivotRows bs) (reducedRow bs p)).mpr
  intro v hv
  rw [rowDot_reducedRow]
  have hfix : kernelProjection bs v = v := by
    apply kernelProjection_fixes
    intro b hb
    exact (mem_commonKernel_iff (pivotRows bs) v).mp hv b.row (List.mem_map.mpr ⟨b,hb,rfl⟩)
  rw [hfix, sub_self]

theorem reducedRow_first (bs : List (PivotRow n)) (hbs : Echelon bs) (b : PivotRow n) (hb : b ∈ bs) :
    ∀ j < b.pivot, reducedRow bs b.pivot j = 0 := by
  have hp : reducedRow bs b.pivot b.pivot = 1 := by rw [reducedRow_at_pivot bs hbs b.pivot b hb, if_pos rfl]
  have hne : reducedRow bs b.pivot ≠ 0 := by
    intro h
    have hc := congrFun h b.pivot
    rw [hp] at hc
    exact one_ne_zero hc
  obtain ⟨c,hc,hfirst⟩ := leading_pivot_of_mem_span bs hbs _ (reducedRow_mem_span bs b.pivot) hne
  have hnz := normalizeRow_pivot_ne_zero (reducedRow bs b.pivot) hne
  rw [hfirst, reducedRow_at_pivot bs hbs b.pivot c hc] at hnz
  have heq : c.pivot = b.pivot := by by_contra h; simp [h] at hnz
  intro j hj
  exact row_zero_before_normalize _ hne j (by rw [hfirst,heq]; exact hj)

def reducedPivot (bs : List (PivotRow n)) (hbs : Echelon bs) (b : PivotRow n) (hb : b ∈ bs) : PivotRow n where
  pivot := b.pivot
  row := reducedRow bs b.pivot
  pivot_one := by rw [reducedRow_at_pivot bs hbs b.pivot b hb, if_pos rfl]
  zero_before := reducedRow_first bs hbs b hb

def reducedBasis (bs : List (PivotRow n)) (hbs : Echelon bs) : List (PivotRow n) :=
  bs.attach.map (fun b => reducedPivot bs hbs b.val b.property)

theorem reducedBasis_pivots (bs : List (PivotRow n)) (hbs : Echelon bs) :
    (reducedBasis bs hbs).map PivotRow.pivot = bs.map PivotRow.pivot := by
  simp only [reducedBasis, List.map_map, Function.comp_def, reducedPivot]
  exact List.attach_map_val (l := bs) (f := PivotRow.pivot)

theorem reducedBasis_length (bs : List (PivotRow n)) (hbs : Echelon bs) :
    (reducedBasis bs hbs).length = bs.length := by simp [reducedBasis]

theorem reducedBasis_echelon (bs : List (PivotRow n)) (hbs : Echelon bs) : Echelon (reducedBasis bs hbs) := by
  have hp : ((reducedBasis bs hbs).map PivotRow.pivot).Pairwise (· < ·) := by
    rw [reducedBasis_pivots]
    simpa only [List.pairwise_map] using hbs
  simpa only [List.pairwise_map] using hp

theorem reducedBasis_span_le (bs : List (PivotRow n)) (hbs : Echelon bs) : pivotSpan (reducedBasis bs hbs) ≤ pivotSpan bs := by
  apply Submodule.span_le.mpr
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  exact reducedRow_mem_span bs c.val.pivot

theorem reducedBasis_span (bs : List (PivotRow n)) (hbs : Echelon bs) : pivotSpan (reducedBasis bs hbs) = pivotSpan bs := by
  apply Submodule.eq_of_le_of_finrank_eq (reducedBasis_span_le bs hbs)
  rw [finrank_pivotSpan (reducedBasis_echelon bs hbs), finrank_pivotSpan hbs, reducedBasis_length]

def Reduced (bs : List (PivotRow n)) : Prop := Echelon bs ∧
  ∀ b ∈ bs, ∀ c ∈ bs, b.row c.pivot = if b.pivot = c.pivot then 1 else 0

theorem reducedBasis_reduced (bs : List (PivotRow n)) (hbs : Echelon bs) : Reduced (reducedBasis bs hbs) := by
  refine ⟨reducedBasis_echelon bs hbs,?_⟩
  intro b hb c hc
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
  change reducedRow bs u.val.pivot v.val.pivot = if u.val.pivot = v.val.pivot then 1 else 0
  rw [reducedRow_at_pivot bs hbs u.val.pivot v.val v.property]
  simp only [eq_comm]

def reducedRowReduce (rows : List (Row n)) : List (PivotRow n) := reducedBasis (rowReduce rows) (rowReduce_echelon rows)

theorem reducedRowReduce_span (rows : List (Row n)) : pivotSpan (reducedRowReduce rows) = rowSpan rows := by
  rw [reducedRowReduce, reducedBasis_span, rowReduce_span]

theorem reducedRowReduce_reduced (rows : List (Row n)) : Reduced (reducedRowReduce rows) := reducedBasis_reduced _ _

end ImpDichotomy.LinearAlgebra

import ImpDichotomy.LinearAlgebra.KernelBasis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Row-span certificates from an augmented transposed kernel

The last homogeneous coordinate is the multiplier of the query. A nonzero
last coordinate can be normalized to one, yielding actual coefficients of
the original rows. Projected unit kernel rows suffice to find such a vector.
-/

namespace ImpDichotomy.LinearAlgebra

variable {n : ℕ}

def rowCombination (rows : List (Row n)) (c : Fin rows.length → ℚ) : Row n := ∑ i, c i • rows.get i

theorem mem_rowSpan_iff_combination (rows : List (Row n)) (q : Row n) :
    q ∈ rowSpan rows ↔ ∃ c : Fin rows.length → ℚ, rowCombination rows c=q := by
  have hs : rowSpan rows=Submodule.span ℚ (Set.range rows.get) := by
    apply congrArg (Submodule.span ℚ)
    ext r
    exact List.mem_iff_get
  rw [hs]
  exact Submodule.mem_span_range_iff_exists_fun ℚ

def augmentedRow (rows : List (Row n)) (q : Row n) (j : Fin n) : Row (rows.length+1) :=
  Fin.snoc (fun i : Fin rows.length => rows.get i j) (-q j)

def augmentedRows (rows : List (Row n)) (q : Row n) : List (Row (rows.length+1)) := List.ofFn (augmentedRow rows q)

theorem augmentedRow_dot (rows : List (Row n)) (q : Row n) (j : Fin n) (v : Row (rows.length+1)) :
    rowDot (augmentedRow rows q j) v=
      rowCombination rows (fun i => v i.castSucc) j-q j*v (Fin.last rows.length) := by
  rw [rowDot,dotProduct,Fin.sum_univ_castSucc]
  simp only [augmentedRow,Fin.snoc_castSucc,Fin.snoc_last,rowCombination,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [mul_comm,neg_mul,sub_eq_add_neg]

theorem mem_augmentedKernel_iff (rows : List (Row n)) (q : Row n) (v : Row (rows.length+1)) :
    v ∈ commonKernel (augmentedRows rows q) ↔
      rowCombination rows (fun i => v i.castSucc)=v (Fin.last rows.length) • q := by
  rw [mem_commonKernel_iff]
  constructor
  · intro h
    funext j
    have hj:=h (augmentedRow rows q j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [augmentedRow_dot,sub_eq_zero] at hj
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using hj
  · intro h r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    rw [augmentedRow_dot,h]
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm,sub_self]

theorem combination_normalize (rows : List (Row n)) (q : Row n) (v : Row (rows.length+1))
    (hv : v ∈ commonKernel (augmentedRows rows q)) (ht : v (Fin.last rows.length)≠0) :
    rowCombination rows (fun i => v i.castSucc/v (Fin.last rows.length))=q := by
  have heq:rowCombination rows (fun i => v i.castSucc/v (Fin.last rows.length))=
      (v (Fin.last rows.length))⁻¹ • rowCombination rows (fun i => v i.castSucc) := by
    simp only [rowCombination,Finset.smul_sum,smul_smul,div_eq_mul_inv,mul_comm]
  rw [heq,(mem_augmentedKernel_iff rows q v).mp hv,smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem mem_rowSpan_iff_augmentedKernel (rows : List (Row n)) (q : Row n) :
    q ∈ rowSpan rows ↔ ∃ v ∈ commonKernel (augmentedRows rows q),v (Fin.last rows.length)≠0 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (mem_rowSpan_iff_combination rows q).mp h
    refine ⟨Fin.snoc c 1,?_,by simp⟩
    rw [mem_augmentedKernel_iff]
    simpa only [Fin.snoc_castSucc,Fin.snoc_last,one_smul] using hc
  · rintro ⟨v,hv,ht⟩
    exact (mem_rowSpan_iff_combination rows q).mpr ⟨_,combination_normalize rows q v hv ht⟩

theorem mem_rowSpan_iff_kernelRow_last (rows : List (Row n)) (q : Row n) :
    q ∈ rowSpan rows ↔ ∃ v ∈ kernelRows (augmentedRows rows q),v (Fin.last rows.length)≠0 := by
  rw [mem_rowSpan_iff_augmentedKernel]
  constructor
  · rintro ⟨v,hv,ht⟩
    by_contra h
    push_neg at h
    have hzero : rowDot v (Pi.single (Fin.last rows.length) 1)=0 := by
      apply rowDot_eq_zero_of_mem_rowSpan (kernelRows (augmentedRows rows q)) _ v
      · intro r hr
        simpa only [rowDot,dotProduct_single_one] using h r hr
      · rwa [rowSpan_kernelRows]
    exact ht (by simpa only [rowDot,dotProduct_single_one] using hzero)
  · rintro ⟨v,hv,ht⟩
    refine ⟨v,?_,ht⟩
    rw [← rowSpan_kernelRows (augmentedRows rows q)]
    exact row_mem_rowSpan hv

end ImpDichotomy.LinearAlgebra

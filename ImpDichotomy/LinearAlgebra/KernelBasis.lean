import ImpDichotomy.LinearAlgebra.KernelTest

/-!
# Executable rational kernel projection

Backward substitution in the normalized echelon rows produces a linear
projection onto their common kernel. Applying it to standard unit vectors
gives an explicit spanning list, including the zero-width and empty-row cases.
Binary bit growth and machine runtime are separate obligations.
-/

namespace ImpDichotomy.LinearAlgebra

def clearEquation {n : ℕ} (b : PivotRow n) : Row n →ₗ[ℚ] Row n :=
  LinearMap.id - (rowDotForm n b.row).smulRight (Pi.single b.pivot (1 : ℚ) : Row n)

@[simp]
theorem clearEquation_apply {n : ℕ} (b : PivotRow n) (v : Row n) :
    clearEquation b v = v - rowDot b.row v • (Pi.single b.pivot (1 : ℚ) : Row n) := rfl

theorem clearEquation_satisfies {n : ℕ} (b : PivotRow n) (v : Row n) :
    rowDot b.row (clearEquation b v) = 0 := by
  simp [clearEquation_apply, rowDot, dotProduct_sub, dotProduct_smul, b.pivot_one]

theorem clearEquation_preserves {n : ℕ} (b : PivotRow n) (r v : Row n)
    (hr : r b.pivot = 0) : rowDot r (clearEquation b v) = rowDot r v := by
  simp [clearEquation_apply, rowDot, dotProduct_sub, dotProduct_smul, hr]

theorem clearEquation_fixes {n : ℕ} (b : PivotRow n) (v : Row n)
    (hv : rowDot b.row v = 0) : clearEquation b v = v := by
  simp [clearEquation_apply, hv]

def kernelProjection {n : ℕ} : List (PivotRow n) → Row n →ₗ[ℚ] Row n
  | [] => LinearMap.id
  | b :: rest => (clearEquation b).comp (kernelProjection rest)

theorem kernelProjection_satisfies {n : ℕ} (bs : List (PivotRow n)) (hbs : Echelon bs)
    (v : Row n) : ∀ b ∈ bs, rowDot b.row (kernelProjection bs v) = 0 := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    have htail : Echelon rest := (List.pairwise_cons.mp hbs).2
    have hhead := (List.pairwise_cons.mp hbs).1
    intro c hc
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact clearEquation_satisfies b _
    · change rowDot c.row (clearEquation b (kernelProjection rest v)) = 0
      rw [clearEquation_preserves b c.row _ (c.zero_before _ (hhead c hc))]
      exact ih htail c hc

theorem kernelProjection_fixes {n : ℕ} (bs : List (PivotRow n)) (v : Row n)
    (hv : ∀ b ∈ bs, rowDot b.row v = 0) : kernelProjection bs v = v := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change clearEquation b (kernelProjection rest v) = v
    rw [ih (fun c hc => hv c (List.mem_cons_of_mem _ hc))]
    exact clearEquation_fixes b v (hv b List.mem_cons_self)

def kernelRows {n : ℕ} (rows : List (Row n)) : List (Row n) :=
  (List.finRange n).map (fun i => kernelProjection (rowReduce rows) (Pi.single i 1))

@[simp]
theorem kernelRows_length {n : ℕ} (rows : List (Row n)) : (kernelRows rows).length = n := by
  simp [kernelRows]

theorem kernelProjection_rowReduce_mem {n : ℕ} (rows : List (Row n)) (v : Row n) :
    kernelProjection (rowReduce rows) v ∈ commonKernel rows := by
  apply (mem_commonKernel_iff rows _).mpr
  intro r hr
  have hr' : r ∈ pivotSpan (rowReduce rows) := by
    rw [rowReduce_span]
    exact row_mem_rowSpan hr
  apply rowDot_eq_zero_of_mem_rowSpan (pivotRows (rowReduce rows)) _ r ?_ hr'
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact kernelProjection_satisfies _ (rowReduce_echelon rows) v c hc

theorem kernelProjection_rowReduce_fixes {n : ℕ} (rows : List (Row n)) (v : Row n)
    (hv : v ∈ commonKernel rows) : kernelProjection (rowReduce rows) v = v := by
  apply kernelProjection_fixes
  intro b hb
  have hb' : b.row ∈ rowSpan rows := by
    rw [← rowReduce_span]
    exact row_mem_rowSpan (List.mem_map.mpr ⟨b, hb, rfl⟩)
  exact hv b.row hb'

theorem rowSpan_kernelRows {n : ℕ} (rows : List (Row n)) :
    rowSpan (kernelRows rows) = commonKernel rows := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact kernelProjection_rowReduce_mem rows _
  · intro v hv
    have hunit (i : Fin n) : kernelProjection (rowReduce rows) (Pi.single i 1) ∈
        rowSpan (kernelRows rows) :=
      row_mem_rowSpan (List.mem_map.mpr ⟨i, by simp, rfl⟩)
    have hsum : v = ∑ i : Fin n, v i • (Pi.single i 1 : Row n) := by
      ext j
      simp [Pi.single_apply]
    have hprojected : kernelProjection (rowReduce rows) v ∈ rowSpan (kernelRows rows) := by
      rw [hsum, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact (rowSpan (kernelRows rows)).smul_mem (v i) (hunit i)
    rwa [kernelProjection_rowReduce_fixes rows v hv] at hprojected

/-- Remove dependent projected unit rows to obtain an actual kernel basis. -/
def kernelBasis {n : ℕ} (rows : List (Row n)) : List (PivotRow n) :=
  rowReduce (kernelRows rows)

theorem kernelBasis_echelon {n : ℕ} (rows : List (Row n)) : Echelon (kernelBasis rows) :=
  rowReduce_echelon _

theorem kernelBasis_span {n : ℕ} (rows : List (Row n)) :
    pivotSpan (kernelBasis rows) = commonKernel rows := by
  rw [kernelBasis, rowReduce_span, rowSpan_kernelRows]

theorem kernelBasis_linearIndependent {n : ℕ} (rows : List (Row n)) :
    LinearIndependent ℚ (fun i : Fin (kernelBasis rows).length =>
      ((kernelBasis rows).get i).row) := echelon_linearIndependent (kernelBasis_echelon rows)

theorem kernelBasis_length {n : ℕ} (rows : List (Row n)) :
    (kernelBasis rows).length = n - rankRows rows := by
  have hnull : Module.finrank ℚ (commonKernel rows) = n - rankRows rows := by
    rw [commonKernel, LinearMap.BilinForm.finrank_orthogonal
      (rowDotForm_nondegenerate n) (rowDotForm_isSymm n).isRefl, ← rankRows_eq_finrank]
    simp
  rw [← kernelBasis_span rows, finrank_pivotSpan (kernelBasis_echelon rows)] at hnull
  exact hnull

end ImpDichotomy.LinearAlgebra

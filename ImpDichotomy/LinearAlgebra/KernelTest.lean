import ImpDichotomy.LinearAlgebra.Echelon
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Executable tests for annihilating a finite rational kernel

A rational query annihilates the common kernel of a finite list of rational
rows exactly when it lies in their row span. The executable Gaussian rank test
therefore decides this universal condition, including empty matrices.
-/

namespace ImpDichotomy.LinearAlgebra

def rowDot {n : ℕ} (r v : Row n) : ℚ := dotProduct r v

def rowDotForm (n : ℕ) : LinearMap.BilinForm ℚ (Row n) := dotProductBilin ℚ ℚ

@[simp]
theorem rowDotForm_apply {n : ℕ} (r v : Row n) : rowDotForm n r v = rowDot r v := rfl

theorem rowDot_comm {n : ℕ} (r v : Row n) : rowDot r v = rowDot v r :=
  dotProduct_comm r v

theorem rowDotForm_isSymm (n : ℕ) : (rowDotForm n).IsSymm :=
  ⟨rowDot_comm⟩

theorem rowDotForm_nondegenerate (n : ℕ) : (rowDotForm n).Nondegenerate := by
  intro r hr
  ext i
  have h := hr (Pi.single i 1)
  change dotProduct r (Pi.single i 1) = 0 at h
  simpa only [dotProduct_single_one, Pi.zero_apply] using h

/-- Vanishing on the listed generators extends to every element of their span. -/
theorem rowDot_eq_zero_of_mem_rowSpan {n : ℕ} (rows : List (Row n)) (v r : Row n)
    (hv : ∀ a ∈ rows, rowDot a v = 0) (hr : r ∈ rowSpan rows) : rowDot r v = 0 := by
  let f : Row n →ₗ[ℚ] ℚ := (rowDotForm n).flip v
  have hle : rowSpan rows ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro a ha
    exact hv a ha
  exact hle hr

/-- The simultaneous homogeneous solutions of the input rows. -/
def commonKernel {n : ℕ} (rows : List (Row n)) : Submodule ℚ (Row n) :=
  (rowDotForm n).orthogonal (rowSpan rows)

theorem mem_commonKernel_iff {n : ℕ} (rows : List (Row n)) (v : Row n) :
    v ∈ commonKernel rows ↔ ∀ r ∈ rows, rowDot r v = 0 := by
  constructor
  · intro hv r hr
    exact hv r (row_mem_rowSpan hr)
  · intro hv r hr
    exact rowDot_eq_zero_of_mem_rowSpan rows v r hv hr

/-- The finite matrix whose rows are the given list, without a nonempty assumption. -/
def rowsMatrix {n : ℕ} (rows : List (Row n)) : Matrix (Fin rows.length) (Fin n) ℚ :=
  fun i => rows.get i

theorem commonKernel_eq_matrix_ker {n : ℕ} (rows : List (Row n)) :
    commonKernel rows = LinearMap.ker (rowsMatrix rows).mulVecLin := by
  ext v
  rw [mem_commonKernel_iff, LinearMap.mem_ker]
  constructor
  · intro hv
    ext i
    exact hv (rows.get i) (List.get_mem rows i)
  · intro hv r hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact congrFun hv i

/-- Finite-dimensional nondegenerate duality identifies the row span with all
functionals vanishing on the common kernel. -/
theorem mem_rowSpan_iff_annihilates_commonKernel {n : ℕ}
    (rows : List (Row n)) (q : Row n) :
    q ∈ rowSpan rows ↔ ∀ v ∈ commonKernel rows, rowDot q v = 0 := by
  constructor
  · intro hq v hv
    exact hv q hq
  · intro hq
    have hdouble : q ∈ (rowDotForm n).orthogonal ((rowDotForm n).orthogonal (rowSpan rows)) := by
      intro v hv
      change rowDot v q = 0
      rw [← rowDot_comm q v]
      exact hq v hv
    rwa [LinearMap.BilinForm.orthogonal_orthogonal (rowDotForm_nondegenerate n)
      (rowDotForm_isSymm n).isRefl] at hdouble

theorem mem_rowSpan_iff_vanishes_on_solutions {n : ℕ}
    (rows : List (Row n)) (q : Row n) :
    q ∈ rowSpan rows ↔
      ∀ v : Row n, (∀ r ∈ rows, rowDot r v = 0) → rowDot q v = 0 := by
  rw [mem_rowSpan_iff_annihilates_commonKernel]
  simp only [mem_commonKernel_iff]

/-- A terminating, executable test for a universal statement about all rational
solutions of the homogeneous equations. -/
def kernelAnnihilationCheck {n : ℕ} (rows : List (Row n)) (q : Row n) : Bool :=
  rowSpanCheck rows q

theorem kernelAnnihilationCheck_eq_true_iff {n : ℕ}
    (rows : List (Row n)) (q : Row n) :
    kernelAnnihilationCheck rows q = true ↔
      ∀ v : Row n, (∀ r ∈ rows, rowDot r v = 0) → rowDot q v = 0 := by
  rw [kernelAnnihilationCheck, rowSpanCheck_eq_true_iff,
    mem_rowSpan_iff_vanishes_on_solutions]

theorem kernelAnnihilationCheck_eq_true_iff_matrix {n : ℕ}
    (rows : List (Row n)) (q : Row n) :
    kernelAnnihilationCheck rows q = true ↔
      ∀ v : Row n, (rowsMatrix rows).mulVec v = 0 → rowDot q v = 0 := by
  rw [kernelAnnihilationCheck, rowSpanCheck_eq_true_iff,
    mem_rowSpan_iff_annihilates_commonKernel, commonKernel_eq_matrix_ker]
  rfl

theorem kernelAnnihilationCheck_eq_false_iff {n : ℕ}
    (rows : List (Row n)) (q : Row n) :
    kernelAnnihilationCheck rows q = false ↔
      ∃ v : Row n, (∀ r ∈ rows, rowDot r v = 0) ∧ rowDot q v ≠ 0 := by
  classical
  constructor
  · intro hfalse
    by_contra hn
    have hall : ∀ v : Row n, (∀ r ∈ rows, rowDot r v = 0) → rowDot q v = 0 := by
      intro v hv
      by_contra hq
      exact hn ⟨v, hv, hq⟩
    have htrue := (kernelAnnihilationCheck_eq_true_iff rows q).mpr hall
    rw [hfalse] at htrue
    contradiction
  · rintro ⟨v, hv, hq⟩
    cases hcheck : kernelAnnihilationCheck rows q with
    | false => rfl
    | true => exact False.elim (hq ((kernelAnnihilationCheck_eq_true_iff rows q).mp hcheck v hv))

@[simp]
theorem kernelAnnihilationCheck_nil_iff {n : ℕ} (q : Row n) :
    kernelAnnihilationCheck [] q = true ↔ q = 0 := by
  rw [kernelAnnihilationCheck, rowSpanCheck_eq_true_iff, rowSpan_nil]
  rfl

@[simp]
theorem kernelAnnihilationCheck_zero_width (rows : List (Row 0)) (q : Row 0) :
    kernelAnnihilationCheck rows q = true := by
  apply (kernelAnnihilationCheck_eq_true_iff rows q).mpr
  intro v hv
  simp [rowDot, dotProduct]

end ImpDichotomy.LinearAlgebra

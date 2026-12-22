import ImpDichotomy.LinearAlgebra.EliminationProvenance
import ImpDichotomy.LinearAlgebra.RationalMatrixClearing

/-! # Echelon entries as ratios of original minors

The last row of a normalized echelon prefix is uniquely determined by its
pivot values and the original rows spanning that prefix. Cramer's rule then
represents every entry by two minors of those original rows.
-/

namespace ImpDichotomy.LinearAlgebra

open scoped BigOperators Matrix

private theorem det_update_last {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ)
    (last : Fin r) (hlast : ∀ i, i ≤ last)
    (htri : B.BlockTriangular id) (hdiag : ∀ i, B i i = 1) (v : Fin r → ℚ) :
    (B.updateCol (last) v).det = v (last) := by
  have hu : (B.updateCol (last) v).BlockTriangular id := by
    intro i j hij
    have hj : j ≠ last := by
      intro heq
      have hm := hlast i
      subst j
      exact (not_lt_of_ge hm) hij
    simpa only [Matrix.updateCol_apply, if_neg hj] using htri hij
  rw [Matrix.det_of_upperTriangular hu]
  calc
    _ = (B.updateCol (last) v) (last) (last) := by
      apply Finset.prod_eq_single (last)
      · intro b _ hb
        simp [hb, hdiag]
      · simp
    _ = _ := by simp

/-- The last normalized echelon row is a Cramer ratio of the original rows
that span this pivot prefix. This is a purely algebraic statement; the next
results apply it to the actual `rowReduce` prefix invariant. -/
theorem echelon_last_original_minor {n r : ℕ}
    (original basis : Matrix (Fin r) (Fin n) ℚ) (pivots : Fin r → Fin n)
    (last : Fin r) (hlast : ∀ i, i ≤ last)
    (hmono : StrictMono pivots)
    (hone : ∀ i, basis i (pivots i) = 1)
    (hzero : ∀ i j, j < pivots i → basis i j = 0)
    (hspan : ∀ i, basis i ∈ Submodule.span ℚ (Set.range (fun k => original k)))
    (j : Fin n) :
    (original.submatrix id pivots).det ≠ 0 ∧
    basis (last) j =
      (original.submatrix id (Function.update pivots (last) j)).det /
      (original.submatrix id pivots).det := by
  classical
  choose coeff hcoeff using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  let C : Matrix (Fin r) (Fin r) ℚ := coeff
  let A := original.submatrix id pivots
  let B := basis.submatrix id pivots
  have hfull : C * original = basis := by
    ext i k
    have hc := congrFun (hcoeff i) k
    simpa only [C, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
  have hrestrict : C * A = B := by
    ext i k
    exact congrFun (congrFun hfull i) (pivots k)
  have htri : B.BlockTriangular id := by
    intro i k hki
    exact hzero i (pivots k) (hmono hki)
  have hdiag : ∀ i, B i i = 1 := hone
  have hdetB : B.det = 1 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_eq_one (fun i _ => hdiag i)
  have hprod : C.det * A.det = 1 := by rw [← Matrix.det_mul, hrestrict, hdetB]
  have hA : A.det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact zero_ne_one hprod
  refine ⟨hA, ?_⟩
  let v : Fin r → ℚ := fun i => original i j
  have hcol : C *ᵥ v = fun i => basis i j := by
    funext i
    exact congrFun (congrFun hfull i) j
  have hupdate : C * (A.updateCol (last) v) = B.updateCol (last) (fun i => basis i j) := by
    rw [Matrix.mul_updateCol, hrestrict, hcol]
  have heq : basis (last) j = C.det * (A.updateCol (last) v).det := by
    rw [← Matrix.det_mul, hupdate, det_update_last B last hlast htri hdiag]
  have hC : C.det = A.det⁻¹ := by
    calc
      C.det = C.det * (A.det * A.det⁻¹) := by rw [mul_inv_cancel₀ hA, mul_one]
      _ = (C.det * A.det) * A.det⁻¹ := by ring
      _ = _ := by rw [hprod, one_mul]
  rw [hC] at heq
  have hup : A.updateCol (last) v = original.submatrix id (Function.update pivots (last) j) := by
    ext a b
    by_cases hb : b = last
    · subst b; simp [A, v]
    · simp [A, v, hb]
  rw [hup] at heq
  simpa only [A, div_eq_mul_inv, mul_comm] using heq

theorem originSpan_eq_span_range {n : ℕ} (bs : List (OriginPivot n)) :
    rowSpan (originRows bs) = Submodule.span ℚ
      (Set.range (fun i : Fin bs.length => (bs.get i).origin)) := by
  apply congrArg (Submodule.span ℚ)
  ext r
  constructor
  · intro hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    exact ⟨i, congrArg OriginPivot.origin hi⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨bs.get i, List.get_mem bs i, rfl⟩

theorem originPrefix_echelon {n : ℕ} (bs : List (OriginPivot n))
    (h : Echelon (eraseOrigins bs)) (q : Fin n) :
    Echelon (eraseOrigins (originPrefix bs q)) := by
  apply List.pairwise_map.mpr
  exact (List.pairwise_map.mp h).filter _

/-- Every entry retained by the actual elimination algorithm is a ratio of
square minors of the original input matrix, of order at most the row width. -/
theorem rowReduce_entry_original_minors {n : ℕ} (rows : List (Row n))
    (b : PivotRow n) (hb : b ∈ rowReduce rows) (j : Fin n) :
    ∃ k ≤ n, ∃ (selected : Fin k → Fin rows.length) (numeratorCols denominatorCols : Fin k → Fin n),
      let A : Matrix (Fin rows.length) (Fin n) ℚ := fun i => rows.get i
      (A.submatrix selected denominatorCols).det ≠ 0 ∧
      b.row j = (A.submatrix selected numeratorCols).det / (A.submatrix selected denominatorCols).det := by
  classical
  rw [← eraseOrigins_rowReduceOrigin] at hb
  obtain ⟨tag, htag, htagbasis⟩ := List.mem_map.mp hb
  subst b
  let ps := originPrefix (rowReduceOrigin rows) tag.basis.pivot
  have hmem : tag ∈ ps := List.mem_filter.mpr ⟨htag, by simp⟩
  obtain ⟨last, hlasttag⟩ := List.mem_iff_get.mp hmem
  have hps : Echelon (eraseOrigins ps) := originPrefix_echelon _
    (by simpa only [eraseOrigins_rowReduceOrigin] using rowReduce_echelon rows) _
  have hmono : StrictMono (fun i : Fin ps.length => (ps.get i).basis.pivot) := by
    intro a b hab
    exact List.pairwise_iff_get.mp (List.pairwise_map.mp hps) a b hab
  have hlast : ∀ i : Fin ps.length, i ≤ last := by
    intro i
    apply hmono.le_iff_le.mp
    have hm := (List.mem_filter.mp (List.get_mem ps i)).2
    have hi := of_decide_eq_true hm
    simpa only [hlasttag] using hi
  have horig : ∀ i : Fin ps.length, (ps.get i).origin ∈ rows := by
    intro i
    exact rowReduceOrigin_origins rows _ (List.mem_filter.mp (List.get_mem ps i)).1
  choose selected hselected using fun i => List.mem_iff_get.mp (horig i)
  let O : Matrix (Fin ps.length) (Fin n) ℚ := fun i => (ps.get i).origin
  let B : Matrix (Fin ps.length) (Fin n) ℚ := fun i => (ps.get i).basis.row
  let pivots : Fin ps.length → Fin n := fun i => (ps.get i).basis.pivot
  have hflag : pivotSpan (eraseOrigins ps) = rowSpan (originRows ps) := by
    have h := rowReduceOrigin_prefixSpan rows tag.basis.pivot
    simpa only [bot_sup_eq] using h
  have hspan : ∀ i, B i ∈ Submodule.span ℚ (Set.range (fun k => O k)) := by
    intro i
    rw [← originSpan_eq_span_range, ← hflag]
    exact row_mem_rowSpan (List.mem_map.mpr
      ⟨(ps.get i).basis, List.mem_map.mpr ⟨ps.get i, List.get_mem ps i, rfl⟩, rfl⟩)
  obtain ⟨hden, heq⟩ := echelon_last_original_minor O B pivots last hlast hmono
    (fun i => (ps.get i).basis.pivot_one) (fun i => (ps.get i).basis.zero_before) hspan j
  have hmatrix (cols : Fin ps.length → Fin n) : O.submatrix id cols =
      Matrix.submatrix (fun i : Fin rows.length => rows.get i) selected cols := by
    ext i k
    exact congrFun (hselected i).symm (cols k)
  refine ⟨ps.length, ?_, selected, Function.update pivots last j, pivots, ?_, ?_⟩
  · have hlen := echelon_length_le hps
    simpa only [eraseOrigins, List.length_map] using hlen
  · rw [← hmatrix pivots]
    exact hden
  · rw [← hmatrix (Function.update pivots last j), ← hmatrix pivots]
    simpa only [B, hlasttag] using heq

end ImpDichotomy.LinearAlgebra

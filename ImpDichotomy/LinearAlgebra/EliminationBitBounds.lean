import ImpDichotomy.LinearAlgebra.EchelonMinorRepresentation

/-! # Polynomial canonical entry bounds for the actual row reducer

These bounds concern normalized rational entries of `rowReduce`, with respect
to the number and width of ORIGINAL input rows. They do not iterate an
unreduced numerator/denominator recurrence through the elimination history.
-/

namespace ImpDichotomy.LinearAlgebra

open Complexity

/-- A deliberately generous polynomial bound on canonical rational entry bits. -/
def eliminationEntryBits (m n width : ℕ) : ℕ :=
  2 * (n*n + n*n + width*(2*m*n+1)*(n+n)) + 4

/-- Every completed pivot entry produced by the existing reducer has a
canonical binary fraction encoding of polynomial length in original dimensions
and original entry width. The proof uses original minors, not a computation-cost
hypothesis. -/
theorem rowReduce_entry_canonical_length {n : ℕ} (rows : List (Row n)) (width : ℕ)
    (hnum : ∀ r ∈ rows, ∀ j, (r j).num.natAbs ≤ 2^width)
    (hden : ∀ r ∈ rows, ∀ j, (r j).den ≤ 2^width)
    (b : PivotRow n) (hb : b ∈ rowReduce rows) (j : Fin n) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat (b.row j))).length ≤
      eliminationEntryBits rows.length n width := by
  obtain ⟨k, hk, selected, numeratorCols, denominatorCols, hdet, heq⟩ :=
    rowReduce_entry_original_minors rows b hb j
  rw [heq]
  have hh := original_minor_ratio_canonical_length
    (fun i : Fin rows.length => rows.get i) width
    (fun i j => hnum (rows.get i) (List.get_mem rows i) j)
    (fun i j => hden (rows.get i) (List.get_mem rows i) j)
    selected numeratorCols selected denominatorCols hdet
  apply hh.trans
  have hsq : k*k ≤ n*n := Nat.mul_le_mul hk hk
  have hsum : k+k ≤ n+n := Nat.add_le_add hk hk
  have hp := Nat.mul_le_mul_left (width*(2*rows.length*n+1)) hsum
  change 2*(k*k+k*k+width*(2*rows.length*n+1)*(k+k))+4 ≤ _
  unfold eliminationEntryBits
  omega

end ImpDichotomy.LinearAlgebra

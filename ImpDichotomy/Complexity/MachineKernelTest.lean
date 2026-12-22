import ImpDichotomy.Complexity.MachineRowSpan
import ImpDichotomy.LinearAlgebra.KernelTest

/-! # Actual polynomial-time annihilation test for a finite rational kernel -/

namespace ImpDichotomy.Complexity.KernelTestMachine

open Turing Computability
open LinearAlgebra

abbrev encoding := RowSpanMachine.encoding
abbrev check := RowSpanMachine.check

noncomputable def computableInPolyTime : TM2ComputableInPolyTime encoding finEncodingBoolBool check :=
  RowSpanMachine.computableInPolyTime

theorem check_canonical {n : ℕ} (rows : List (Row n)) (q : Row n) :
    check (rows.map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow q) = kernelAnnihilationCheck rows q :=
  RowSpanMachine.check_canonical rows q

theorem check_canonical_eq_true_iff {n : ℕ} (rows : List (Row n)) (q : Row n) :
    check (rows.map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow q) = true ↔
      ∀ v : Row n, (∀ r ∈ rows, rowDot r v = 0) → rowDot q v = 0 := by
  rw [check_canonical, kernelAnnihilationCheck_eq_true_iff]

theorem check_canonical_eq_true_iff_matrix {n : ℕ} (rows : List (Row n)) (q : Row n) :
    check (rows.map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow q) = true ↔
      ∀ v : Row n, (rowsMatrix rows).mulVec v = 0 → rowDot q v = 0 := by
  rw [check_canonical, kernelAnnihilationCheck_eq_true_iff_matrix]

theorem check_canonical_eq_false_iff {n : ℕ} (rows : List (Row n)) (q : Row n) :
    check (rows.map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow q) = false ↔
      ∃ v : Row n, (∀ r ∈ rows, rowDot r v = 0) ∧ rowDot q v ≠ 0 := by
  rw [check_canonical, kernelAnnihilationCheck_eq_false_iff]

end ImpDichotomy.Complexity.KernelTestMachine

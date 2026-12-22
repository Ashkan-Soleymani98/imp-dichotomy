import ImpDichotomy.Complexity.MachineNonlinkedPrimeEquations
import ImpDichotomy.Complexity.IndependentCoordinateRowWidths
import ImpDichotomy.Complexity.IndependentCoordinateInvariant

/-! # Sparse output agrees with every actual retained named equation -/

namespace ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

open Algebra CSP

variable (p : ℕ) [Fact p.Prime]

private theorem ofFn_getD_of_length {A : Type} [Zero A] (xs : List A) {n : ℕ} (hn : xs.length=n) :
    List.ofFn (fun i : Fin n=>xs[i.val]?.getD 0)=xs := by
  subst n
  have he : (fun i : Fin xs.length=>xs[i.val]?.getD 0)=xs.get := by
    funext i
    simp only [List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]
  rw [he,List.ofFn_get]

theorem write_holds_row (width : ℕ)
    (row : IndependentCoordinateMachine.Row (K := PrimeCoordinatePinMachine.Name) (F := ZMod p))
    (hwidth : row.HasWidth) (values : ∀q : ℕ,ℕ→ZMod q) :
    (write p width row).Holds values ↔
      IndependentCoordinateMachine.RowHolds row (fun name=>values p (number width name)) := by
  let anchor : Fin row.1.length→ZMod p := fun i=>row.2.1[i.val]?.getD 0
  let coefficients : Fin row.1.length→ZMod p := fun i=>row.2.2.1[i.val]?.getD 0
  have ha : List.ofFn anchor=row.2.1 := ofFn_getD_of_length _ hwidth.1
  have hc : List.ofFn coefficients=row.2.2.1 := ofFn_getD_of_length _ hwidth.2
  have hnames : List.ofFn row.1.get=row.1 := List.ofFn_get _
  have h := write_canonical p width row.1.get anchor coefficients row.2.2.2 values
  rw [hnames,ha,hc] at h
  exact h

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem run_rows_iff_named (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D))
    (values : ∀q : ℕ,ℕ→ZMod q) :
    (∀e∈(run p w hm alphabet solve raw).2,e.Holds values) ↔
      IndependentCoordinateMachine.RowsHold
        (NonlinkedPrimeLearningMachine.runAll p w hm alphabet solve raw).2.2.1
        (fun name=>values p (number (LinearKernelWitnessCatalogue.blockWidth w hm) name)) := by
  let learned := NonlinkedPrimeLearningMachine.runAll p w hm alphabet solve raw
  have hwidth : ∀rw∈learned.2.2.1,IndependentCoordinateMachine.Row.HasWidth rw :=
    IndependentCoordinateMachine.checkedRun_rows_hasWidth alphabet _ _
  change (∀e∈learned.2.2.1.map (write p (LinearKernelWitnessCatalogue.blockWidth w hm)),e.Holds values) ↔ _
  constructor
  · intro h rw hrw
    exact (write_holds_row p _ rw (hwidth rw hrw) values).mp
      (h _ (List.mem_map.mpr ⟨rw,hrw,rfl⟩))
  · intro h e he
    obtain ⟨rw,hrw,rfl⟩ := List.mem_map.mp he
    exact (write_holds_row p _ rw (hwidth rw hrw) values).mpr (h rw hrw)

end ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

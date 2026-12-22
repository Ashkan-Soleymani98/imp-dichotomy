import ImpDichotomy.Complexity.MachineMaintainedImageRound
import ImpDichotomy.Complexity.MaintainedSparseCutSizes
import ImpDichotomy.Complexity.NonlinkedCrucialBatchSizes

/-!
# Source-only growth bound for a genuine linked/nonlinked image round

A linked round appends at most one source-bounded sparse equation; a
nonlinked round appends the actual all-prime source-bounded batch. The
fixed original reference is the only input to the increment polynomial.
-/

namespace ImpDichotomy.Complexity.MaintainedImageRoundMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem append_batch_encoded_length (store : Store (D := D)) (batch : MaintainedEquationChartMachine.Rows) :
    ((encoding (D := D)).encode (MaintainedEquationBatchMachine.append (store,batch))).length=
      ((encoding (D := D)).encode store).length+
        (MaintainedEquationChartMachine.rowsEncoding.encode batch).length := by
  simp only [MaintainedEquationBatchMachine.append,MaintainedEquationChartMachine.encoding,
    ProductMachine.encoding_length,MaintainedEquationChartMachine.rowsEncoding,FoldMachine.listEncoding,
    FoldMachine.encodeList_append,List.length_append]
  omega

theorem append_row_encoded_length (store : Store (D := D)) (row : IndexedPrimeEquationMachine.Equation) :
    ((encoding (D := D)).encode (MaintainedEquationChartMachine.append store row)).length=
      ((encoding (D := D)).encode store).length+
        (IndexedPrimeEquationMachine.equationEncoding.encode row).length+1 := by
  have h := append_batch_encoded_length store [row]
  simpa only [MaintainedEquationBatchMachine.append,MaintainedEquationChartMachine.append,
    MaintainedEquationChartMachine.rowsEncoding,FoldMachine.listEncoding,FoldMachine.encodeList_cons,
    FoldMachine.encodeList_nil,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Nat.add_zero,Nat.add_assoc] using h

theorem linked_store_encoded_length_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (store : Store (D := D)) :
    ((encoding (D := D)).encode (linked w hm R solve store).2.1).length ≤
      ((encoding (D := D)).encode store).length+MaintainedMixedCutMachine.rowBudget w hm store.2+1 := by
  let input := MaintainedLinearRoundMachine.stepInput w hm R solve store
  change ((encoding (D := D)).encode (MaintainedMixedStepMachine.next w hm solve input)).length ≤ _
  by_cases hselected : (MaintainedMixedStepMachine.cut w hm solve input).1=true
  · rw [MaintainedMixedStepMachine.next_of_selected w hm solve input hselected,append_row_encoded_length]
    have hsize := MaintainedMixedCutMachine.selected_row_encoded_length_le w hm solve
      (MaintainedMixedStepMachine.context w hm input) hselected
    change (IndexedPrimeEquationMachine.equationEncoding.encode (MaintainedMixedStepMachine.cut w hm solve input).2).length ≤
      MaintainedMixedCutMachine.rowBudget w hm store.2 at hsize
    exact Nat.add_le_add_right (Nat.add_le_add_left hsize _) 1
  · simp only [MaintainedMixedStepMachine.next,hselected,Bool.false_eq_true,if_false]
    dsimp only [input,MaintainedLinearRoundMachine.stepInput]
    omega

noncomputable def incrementPolynomial (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) : Polynomial ℕ :=
  MaintainedMixedCutMachine.rowPolynomial w hm+1+
    NonlinkedImageEquationMachine.crucialBatchSizePolynomial (R := R) w hm solve hsolve

theorem nonlinked_store_encoded_length_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (store : Store (D := D)) :
    ((encoding (D := D)).encode (nonlinked w hm R solve store).2.1).length ≤
      ((encoding (D := D)).encode store).length+
        (NonlinkedImageEquationMachine.crucialBatchSizePolynomial (R := R) w hm solve hsolve).eval
          ((ScopedInstanceMachine.encoding (D := D)).encode store.2).length := by
  change ((encoding (D := D)).encode (MaintainedEquationBatchMachine.append
    (store,NonlinkedImageEquationMachine.rows w hm solve
      (MaintainedLinearRoundMachine.query w hm R solve store)))).length ≤ _
  rw [append_batch_encoded_length]
  exact Nat.add_le_add_left (NonlinkedImageEquationMachine.maintained_rows_encoded_length_le_source w hm solve hsolve store) _

theorem candidate_store_encoded_length_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (store : Store (D := D)) :
    ((encoding (D := D)).encode (candidate w hm R solve store).2.1).length ≤
      ((encoding (D := D)).encode store).length+
        (incrementPolynomial w hm R solve hsolve).eval ((ScopedInstanceMachine.encoding (D := D)).encode store.2).length := by
  have hnonlinked := nonlinked_store_encoded_length_le w hm R solve hsolve store
  have hlinked := linked_store_encoded_length_le w hm R solve store
  have hrow := MaintainedMixedCutMachine.rowBudget_le_polynomial w hm store.2
  simp only [incrementPolynomial,Polynomial.eval_add,Polynomial.eval_one]
  unfold candidate
  split <;> omega

theorem next_encoded_length_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (store : Store (D := D)) :
    ((encoding (D := D)).encode (next w hm R solve store)).length ≤
      ((encoding (D := D)).encode store).length+
        (incrementPolynomial w hm R solve hsolve).eval ((ScopedInstanceMachine.encoding (D := D)).encode store.2).length := by
  unfold next
  split
  · exact candidate_store_encoded_length_le w hm R solve hsolve store
  · omega

end ImpDichotomy.Complexity.MaintainedImageRoundMachine

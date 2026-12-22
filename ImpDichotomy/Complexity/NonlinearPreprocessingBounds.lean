import ImpDichotomy.Complexity.MachineNonlinearPreprocessing

/-! # All-raw iteration count, unchanged scopes and constant retained word size -/

namespace ImpDichotomy.Complexity.NonlinearPreprocessingMachine

variable {D : Type} [Fintype D] [DecidableEq D] {R k m : ℕ}

theorem advance_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2 (advance (R := R) domain w solve (a,state)).2.2 := by
  dsimp only [advance]
  split
  · exact ScopedReductionStepMachine.SameShape.refl _
  · exact step_shape domain w solve _

theorem fold_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (FoldMachine.fold (advance (R := R) domain w solve) xs state).2.2 := by
  induction xs generalizing state with
  | nil => exact ScopedReductionStepMachine.SameShape.refl _
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    exact (advance_shape domain w solve a state).trans (ih _)

theorem run_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (run (R := R) domain w solve raw).2.2 :=
  fold_shape domain w solve _ (ScopedReductionIterationMachine.setup raw).2

theorem run_encoding_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ((stateEncoding (D := D)).encode (run (R := R) domain w solve raw)).length=
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length+4 := by
  rw [ScopedReductionStepMachine.result_encoding_length,(run_shape domain w solve raw).encoding_length]

theorem fuel_length (raw : ScopedInstanceMachine.Data (D := D)) :
    (ScopedReductionIterationMachine.setup raw).1.length=DomainTableMachine.mass raw.2.1+1 := by
  simp only [ScopedReductionIterationMachine.setup,List.length_append,List.length_singleton,
    DomainTableMachine.massMarkers_length,DomainTableMachine.mass]

theorem fuel_length_le (raw : ScopedInstanceMachine.Data (D := D)) :
    (ScopedReductionIterationMachine.setup raw).1.length≤raw.2.1.length*Fintype.card D+1 := by
  rw [fuel_length]
  have hm (domains : List (Finset D)) : DomainTableMachine.mass domains≤domains.length*Fintype.card D := by
    induction domains with
    | nil => simp [DomainTableMachine.mass]
    | cons S domains ih =>
      have hc := Finset.card_le_univ S
      simp only [DomainTableMachine.mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      change S.card+DomainTableMachine.mass domains≤domains.length*Fintype.card D+Fintype.card D
      omega
  exact Nat.add_le_add_right (hm _) 1

end ImpDichotomy.Complexity.NonlinearPreprocessingMachine

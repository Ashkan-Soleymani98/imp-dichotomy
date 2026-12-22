import ImpDichotomy.Complexity.MachineIndependentCoordinateLearning

/-! # Exact widths of every literal equation retained by the prefix learner -/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

def Row.HasWidth (row : Row (K := K) (F := F)) : Prop :=
  row.2.1.length=row.1.length ∧ row.2.2.1.length=row.1.length

theorem row_hasWidth (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) : (row alphabet solve data).HasWidth := by
  have h := AffineLearningMachine.fullEquation_lengths alphabet
    (CoordinateProjectionQueryMachine.query solve)
    (IndependentProjectionLearningMachine.declarations (projectionContext data),projectionContext data)
  simpa only [Row.HasWidth,row,IndependentProjectionLearningMachine.learned,
    IndependentProjectionLearningMachine.declarations,List.length_map] using h

theorem advance_rows_hasWidth (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C))
    (h : ∀rw∈data.2.2.1,Row.HasWidth rw) : ∀rw∈(advance alphabet solve data).2.1,Row.HasWidth rw := by
  unfold advance
  split
  · exact h
  · intro rw hrw
    rcases List.mem_cons.mp hrw with rfl|hrw
    · exact row_hasWidth alphabet solve data
    · exact h rw hrw

theorem fold_rows_hasWidth (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (xs : List K) (state : State (K := K) (F := F) (C := C))
    (h : ∀rw∈state.2.1,Row.HasWidth rw) :
    ∀rw∈(FoldMachine.fold (advance alphabet solve) xs state).2.1,Row.HasWidth rw := by
  induction xs generalizing state with
  | nil => exact h
  | cons k xs ih =>
    rw [FoldMachine.fold_cons]
    exact ih _ (advance_rows_hasWidth alphabet solve (k,state) h)

theorem run_rows_hasWidth (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) (data : List K×C) :
    ∀rw∈(run alphabet solve data).2.1,Row.HasWidth rw :=
  fold_rows_hasWidth alphabet solve data.1 ([],([],data.2)) (by intro rw hrw; cases hrw)

theorem checkedRun_rows_hasWidth (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) (data : List K×C) :
    ∀rw∈(checkedRun alphabet solve data).2.2.1,Row.HasWidth rw := by
  unfold checkedRun
  split
  · exact run_rows_hasWidth alphabet solve data
  · intro rw hrw
    cases hrw

end ImpDichotomy.Complexity.IndependentCoordinateMachine

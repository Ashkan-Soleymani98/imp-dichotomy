import ImpDichotomy.Complexity.MachineIndependentCoordinateStep
import ImpDichotomy.Complexity.AffineLearningOutputSizes

/-! # Source-size bounds for the actual independent-prefix state

Every learned row names only the current target and previously independent
coordinates. Its two field vectors have exactly that length. Thus retained
state is polynomial in the original list and context, even though the
polynomial query program is called at every step.
-/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

open Turing Computability MachineComposition

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

def namesSize (ek : FinEncoding K) (names : List K) : ℕ := (FoldMachine.encodeList ek names).length

theorem namesSize_cons (ek : FinEncoding K) (k : K) (names : List K) :
    namesSize ek (k::names)=(ek.encode k).length+1+namesSize ek names := by
  simp only [namesSize,FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
  omega

theorem namesSize_append (ek : FinEncoding K) (xs ys : List K) :
    namesSize ek (xs++ys)=namesSize ek xs+namesSize ek ys := by
  simp only [namesSize,FoldMachine.encodeList_append,List.length_append]

theorem advance_namesSize_le (ek : FinEncoding K) (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) :
    namesSize ek (advance alphabet solve data).1 ≤ namesSize ek data.2.1+(ek.encode data.1).length+1 := by
  unfold advance
  split
  · rw [namesSize_append,namesSize_cons]
    simp only [namesSize,FoldMachine.encodeList_nil,List.length_nil]
    omega
  · change namesSize ek data.2.1 ≤ _
    omega

theorem row_encoded_length (ek : FinEncoding K) (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) :
    ((rowEncoding (F := F) ek).encode (row alphabet solve data)).length=
      namesSize ek (data.1::data.2.1)+4*(data.2.1.length+1)+4 := by
  rw [row,rowEncoding,ProductMachine.encoding_length]
  rw [IndependentProjectionLearningMachine.learned,AffineLearningMachine.fullEquation_encoded_length]
  simp only [projectionContext,IndependentProjectionLearningMachine.declarations,List.length_map,List.length_cons]
  rfl

theorem advance_encoded_length_le (ek : FinEncoding K) (ec : FinEncoding C) (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : K×State (K := K) (F := F) (C := C)) :
    ((stateEncoding (F := F) ek ec).encode (advance alphabet solve data)).length ≤
      ((stateEncoding (F := F) ek ec).encode data.2).length+
        6*(namesSize ek data.2.1+(ek.encode data.1).length+2) := by
  have hcount := FoldMachine.length_le_encodeList_length ek (data.1::data.2.1)
  change data.2.1.length+1 ≤ namesSize ek (data.1::data.2.1) at hcount
  have hrow := row_encoded_length ek alphabet solve data
  rw [namesSize_cons] at hcount hrow
  unfold advance
  split
  · have hn := namesSize_append ek data.2.1 [data.1]
    rw [namesSize_cons] at hn
    simp only [namesSize,FoldMachine.encodeList_nil,List.length_nil] at hn
    simp only [stateEncoding,ProductMachine.encoding_length,FoldMachine.listEncoding]
    dsimp only [namesSize] at hcount hrow ⊢
    omega
  · simp only [stateEncoding,ProductMachine.encoding_length,FoldMachine.listEncoding,
      FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    dsimp only [namesSize] at hcount hrow ⊢
    omega

theorem fold_namesSize_le (ek : FinEncoding K) (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (xs : List K) (state : State (K := K) (F := F) (C := C)) :
    namesSize ek (FoldMachine.fold (advance alphabet solve) xs state).1 ≤
      namesSize ek state.1+namesSize ek xs := by
  induction xs generalizing state with
  | nil => simp only [FoldMachine.fold_nil,namesSize,FoldMachine.encodeList_nil,List.length_nil,Nat.add_zero,le_refl]
  | cons k xs ih =>
    rw [FoldMachine.fold_cons,namesSize_cons]
    have hi := ih (advance alphabet solve (k,state))
    have hs := advance_namesSize_le ek alphabet solve (k,state)
    dsimp only at hs
    omega

end ImpDichotomy.Complexity.IndependentCoordinateMachine

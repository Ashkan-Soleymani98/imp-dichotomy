import ImpDichotomy.Complexity.MachineAffineEquationStep

/-! # All-raw retained-size bounds for append and Gaussian regeneration

The current declaration word is retained exactly. One row is appended, with
one coefficient per supplied point coordinate. In a maintained loop the
regenerated point always has the declaration length, even on malformed rows,
so each subsequent retained-system increase is linear in that fixed length.
-/

namespace ImpDichotomy.Complexity.AffineEquationTransportMachine

open FiniteFieldRowMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem coefficients_length (input : Input (F := F)) : (transport input).2.2.length=input.1.length := by
  change (FiniteFieldPinMachine.findSolution (dualSystem input)).2.length=_
  rw [FiniteFieldPinMachine.findSolution_length]
  simp only [dualSystem,List.length_map]

end ImpDichotomy.Complexity.AffineEquationTransportMachine

namespace ImpDichotomy.Complexity.AffineEquationStepMachine

open FiniteFieldRowMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

@[simp] theorem nextState_declarations (input : State (F := F) × AffineEquationTransportMachine.Input (F := F)) :
    (nextState input).1=input.1.1 := rfl

@[simp] theorem nextState_row_count (input : State (F := F) × AffineEquationTransportMachine.Input (F := F)) :
    (nextState input).2.length=input.1.2.length+1 := by
  simp only [nextState,appendRow,List.length_append,List.length_cons,List.length_nil]

theorem appendRow_encoded_length (state : State (F := F)) (row : RowData F) :
    ((stateEncoding (F := F)).encode (appendRow (state,row))).length=
      ((stateEncoding (F := F)).encode state).length+2*row.2.length+3 := by
  simp only [stateEncoding,FiniteFieldPinMachine.systemEncoding,FoldMachine.inputEncoding,appendRow,
    ProductMachine.encoding_length,rowsEncoding,FoldMachine.listEncoding]
  rw [FoldMachine.encodeList_append,List.length_append,FoldMachine.encodeList_cons,FoldMachine.encodeList_nil]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,row_encoding_length]
  omega

theorem nextState_encoded_length (input : State (F := F) × AffineEquationTransportMachine.Input (F := F)) :
    ((stateEncoding (F := F)).encode (nextState input)).length=
      ((stateEncoding (F := F)).encode input.1).length+2*input.2.1.length+3 := by
  rw [nextState,appendRow_encoded_length,AffineEquationTransportMachine.coefficients_length]

theorem regenerated_point_length (input : State (F := F) × AffineEquationTransportMachine.Input (F := F)) :
    (run input).2.2.1.2.length=input.1.1.length := by
  change (FiniteFieldPinMachine.findSolution (nextState input)).2.length=_
  rw [FiniteFieldPinMachine.findSolution_length,nextState_declarations]

end ImpDichotomy.Complexity.AffineEquationStepMachine

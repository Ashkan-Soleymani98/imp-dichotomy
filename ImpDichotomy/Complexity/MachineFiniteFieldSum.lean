import ImpDichotomy.Complexity.MachineFiniteFieldRows

/-! # Actual linear-time summation of fixed finite-field letters -/

namespace ImpDichotomy.Complexity.FiniteFieldRowMachine

open Turing Computability

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def sumAutomaton : FiniteAutomaton (FoldMachine.ListSymbol F) F F where
  start := 0
  step state token := match token with | .data a => state+a | .separator => state
  finish := id

theorem fold_sum_encode (xs : List F) (state : F) :
    (FoldMachine.encodeList (scalarEncoding (F := F)) xs).foldl sumAutomaton.step state=state+xs.sum := by
  induction xs generalizing state with
  | nil => simp [FoldMachine.encodeList_nil]
  | cons a xs ih =>
    change (FoldMachine.encodeList scalarEncoding xs).foldl sumAutomaton.step (state+a)=state+(a+xs.sum)
    rw [ih,add_assoc]

noncomputable def sumComputableInPolyTime :
    TM2ComputableInPolyTime (coefficientsEncoding (F := F)) scalarEncoding List.sum where
  tm := FiniteAutomatonMachine.computer (sumAutomaton (F := F))
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X+1
  outputsFun xs := by
    have h:=FiniteAutomatonMachine.computer_outputs (sumAutomaton (F := F))
      (FoldMachine.encodeList scalarEncoding xs)
    have hr : (sumAutomaton (F := F)).run (FoldMachine.encodeList scalarEncoding xs)=xs.sum := by
      change (FoldMachine.encodeList (scalarEncoding (F := F)) xs).foldl (sumAutomaton (F := F)).step (0 : F)=xs.sum
      exact (fold_sum_encode xs (0 : F)).trans (zero_add _)
    change TM2OutputsInTime (FiniteAutomatonMachine.computer (sumAutomaton (F := F)))
      ((FoldMachine.encodeList scalarEncoding xs).map id) (some ([xs.sum].map id)) _
    simpa only [hr,List.map_id,coefficientsEncoding,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using h

end ImpDichotomy.Complexity.FiniteFieldRowMachine

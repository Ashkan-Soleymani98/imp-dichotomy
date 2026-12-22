import ImpDichotomy.Complexity.MachineAffineSparseEquation
import ImpDichotomy.Complexity.AffineEquationRankDrop
import ImpDichotomy.Complexity.FiniteFieldAffineSpec

/-! # Actual equation append and Gaussian affine regeneration

A transported ambient row is appended to the current finite-field system.
The next flag, particular solution and independent kernel basis are produced
by the existing real Gaussian programs. Both the dual-transport flag and the
new Gaussian flag remain explicit. This is one actual learning-loop step,
not an assumed step-cost or a completed CSP outer iteration.
-/

namespace ImpDichotomy.Complexity.AffineEquationStepMachine

open Turing Computability MachineComposition FiniteFieldRowMachine
open CSP.FiniteFieldColumnElimination

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev State := List Unit × List (RowData F)
abbrev AffineOutput := (Bool × List F) × List (ℕ × List F)
def stateEncoding := FiniteFieldPinMachine.systemEncoding (F := F)
def affineOutputEncoding := ProductMachine.encoding (WitnessSearchMachine.outputEncoding (D := F))
  (FiniteFieldBasisMachine.basisEncoding (F := F))
def appendEncoding := ProductMachine.encoding (stateEncoding (F := F)) (rowEncoding (F := F))
def inputEncoding := ProductMachine.encoding (stateEncoding (F := F)) (AffineEquationTransportMachine.inputEncoding (F := F))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding (stateEncoding (F := F)) (affineOutputEncoding (F := F)))

def appendRow (input : State (F := F) × RowData F) : State (F := F) := (input.1.1,input.1.2++[input.2])

noncomputable def appendComputableInPolyTime :
    TM2ComputableInPolyTime (appendEncoding (F := F)) (stateEncoding (F := F)) appendRow := by
  have hs:=productFirstTotalComputableInPolyTime (stateEncoding (F := F)) (rowEncoding (F := F))
  have hr:=productSecondTotalComputableInPolyTime (stateEncoding (F := F)) (rowEncoding (F := F))
  have hc:=MachineComposition.comp hs (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (rowsEncoding (F := F)))
  have ho:=MachineComposition.comp hs (productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (rowsEncoding (F := F)))
  have hnew:=MachineComposition.comp hr (FoldMachine.singletonComputableInPolyTime (rowEncoding (F := F)))
  have hrows:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hnew)
    (FoldMachine.appendComputableInPolyTime (rowEncoding (F := F)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hrows

noncomputable def nextState (input : State (F := F) × AffineEquationTransportMachine.Input (F := F)) : State (F := F) :=
  appendRow (input.1,(AffineEquationTransportMachine.transport input.2).2)

noncomputable def nextStateComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (stateEncoding (F := F)) nextState := by
  have hs:=productFirstTotalComputableInPolyTime (stateEncoding (F := F)) (AffineEquationTransportMachine.inputEncoding (F := F))
  have hi:=productSecondTotalComputableInPolyTime (stateEncoding (F := F)) (AffineEquationTransportMachine.inputEncoding (F := F))
  have hr:=MachineComposition.comp (MachineComposition.comp hi (AffineEquationTransportMachine.computableInPolyTime (F := F)))
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (rowEncoding (F := F)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hr) appendComputableInPolyTime

noncomputable def run (input : State (F := F) × AffineEquationTransportMachine.Input (F := F)) :
    Bool × (State (F := F) × AffineOutput (F := F)) :=
  ((AffineEquationTransportMachine.transport input.2).1,(nextState input,FiniteFieldBasisMachine.output (nextState input)))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (resultEncoding (F := F)) run := by
  have hi:=productSecondTotalComputableInPolyTime (stateEncoding (F := F)) (AffineEquationTransportMachine.inputEncoding (F := F))
  have hf:=MachineComposition.comp (MachineComposition.comp hi (AffineEquationTransportMachine.computableInPolyTime (F := F)))
    (productFirstTotalComputableInPolyTime finEncodingBoolBool (rowEncoding (F := F)))
  have hs:=nextStateComputableInPolyTime (F := F)
  have ho:=MachineComposition.comp hs (FiniteFieldBasisMachine.computableInPolyTime (F := F))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs ho)

variable {n k : ℕ}

theorem run_spec (rows : List (Equation F n)) (point : Fin n → F) (basis : Fin k → Fin n → F)
    (hlin : LinearIndependent F basis) (labels : Fin k → ℕ) (anchor c : Fin k → F) (target : F) :
    ∃ a : Fin n → F,(∀ i,AffineEquationTransport.dot a (basis i)=c i) ∧
      let nextRows:=rows++[AffineEquationTransport.transportedRow point a anchor c target]
      run ((List.replicate n (),rows.map canonical),AffineEquationTransportMachine.canonicalInput point basis labels anchor c target)=
        (true,((List.replicate n (),nextRows.map canonical),
          FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical))) := by
  obtain ⟨a,ha,hout⟩:=AffineEquationTransportMachine.transport_spec point basis hlin labels anchor c target
  refine ⟨a,ha,?_⟩
  simp only [run,nextState,hout,appendRow,List.map_append,List.map_cons,List.map_nil]

/-- A nonrejecting learned `target=1` step strictly lowers the actual old kernel rank. -/
theorem successful_step_rank_drop (rows : List (Equation F n)) (point : Fin n → F)
    (hpoint : point∈FiniteFieldPinMachine.solutionSet rows) (basis : Fin k → Fin n → F)
    (hlin : LinearIndependent F basis) (hspan : Submodule.span F (Set.range basis)=FiniteFieldBasisMachine.kernel rows)
    (labels : Fin k → ℕ) (anchor c : Fin k → F) :
    ∃ a : Fin n → F,
      let nextRows:=rows++[AffineEquationTransport.transportedRow point a anchor c 1]
      run ((List.replicate n (),rows.map canonical),AffineEquationTransportMachine.canonicalInput point basis labels anchor c 1)=
        (true,((List.replicate n (),nextRows.map canonical),
          FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical))) ∧
      (((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true) ↔ Satisfiable nextRows) ∧
      ((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true →
        Module.finrank F (FiniteFieldBasisMachine.kernel nextRows)<Module.finrank F (FiniteFieldBasisMachine.kernel rows)) := by
  obtain ⟨a,ha,hout⟩:=run_spec rows point basis hlin labels anchor c 1
  refine ⟨a,hout,?_,?_⟩
  · obtain ⟨indices,directions,ho,hn,hli,hs,hcount,hflag,hparticular⟩:=
      FiniteFieldBasisMachine.output_affine_spec (rows++[AffineEquationTransport.transportedRow point a anchor c 1])
    exact hflag
  · intro hflag
    have hsat : Satisfiable (rows++[AffineEquationTransport.transportedRow point a anchor c 1]) := by
      obtain ⟨indices,directions,ho,hn,hli,hs,hcount,hf,hparticular⟩:=
        FiniteFieldBasisMachine.output_affine_spec (rows++[AffineEquationTransport.transportedRow point a anchor c 1])
      exact hf.mp hflag
    exact AffineEquationTransport.rank_drop_of_satisfiable_one rows point a hpoint basis hspan anchor c ha hsat

end ImpDichotomy.Complexity.AffineEquationStepMachine

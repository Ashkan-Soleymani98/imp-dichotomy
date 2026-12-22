import ImpDichotomy.Complexity.MachineCurrentAffineLearning
import ImpDichotomy.Complexity.MachineLinearTemplateFibres

/-! # Actual maintained-coordinate prime learning and Gaussian update

The current matrix supplies its actual affine point/basis. Fresh query
parameters are evaluated in that map, then the fixed reference quotient map
is used with the separate queried constraint arrays. The learned equation is
transported back to current ambient coordinates, appended, and regenerated.
The old Gaussian, outside-probe and dual/new-Gaussian flags remain distinct.
-/

namespace ImpDichotomy.Complexity.CurrentPrimeLearningStepMachine

open Turing Computability MachineComposition Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev State := AffineEquationStepMachine.State (F := ZMod p)
abbrev AffineData := FiniteFieldAffineMapMachine.AffineData (F := ZMod p)
abbrev References := LinearTemplateFibreMachine.References (D := D)
def inputEncoding := ProductMachine.encoding (AffineEquationStepMachine.stateEncoding (F := ZMod p))
  (LinearTemplateFibreMachine.referencesEncoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingBoolBool (AffineEquationStepMachine.resultEncoding (F := ZMod p)))

noncomputable def current (state : State p) : AffineData p :=
  ((FiniteFieldBasisMachine.output state).1.2,(FiniteFieldBasisMachine.output state).2)

noncomputable def currentComputableInPolyTime :
    TM2ComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
      (FiniteFieldAffineMapMachine.affineEncoding (F := ZMod p)) (current p) := by
  have ho:=FiniteFieldBasisMachine.computableInPolyTime (F := ZMod p)
  have hp:=MachineComposition.comp (MachineComposition.comp ho
    (productFirstTotalComputableInPolyTime (WitnessSearchMachine.outputEncoding (D := ZMod p))
      (FiniteFieldBasisMachine.basisEncoding (F := ZMod p))))
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)))
  have hb:=MachineComposition.comp ho (productSecondTotalComputableInPolyTime (WitnessSearchMachine.outputEncoding (D := ZMod p))
    (FiniteFieldBasisMachine.basisEncoding (F := ZMod p)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hb

noncomputable def context (input : State p × References (D := D)) : AffineData p × References (D := D) :=
  (current p input.1,input.2)

noncomputable def contextComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D) p)
      (CurrentAffineLearningMachine.contextEncoding (F := ZMod p) (LinearTemplateFibreMachine.referencesEncoding (D := D))) (context p) := by
  have hs:=productFirstTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
    (LinearTemplateFibreMachine.referencesEncoding (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator (MachineComposition.comp hs (currentComputableInPolyTime p))
    (productSecondTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
      (LinearTemplateFibreMachine.referencesEncoding (D := D)))

noncomputable def oldGaussian (input : State p × References (D := D)) : Bool :=
  (FiniteFieldBasisMachine.output input.1).1.1

noncomputable def oldGaussianComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) finEncodingBoolBool (oldGaussian p) := by
  have hs:=productFirstTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
    (LinearTemplateFibreMachine.referencesEncoding (D := D))
  have ho:=MachineComposition.comp hs (FiniteFieldBasisMachine.computableInPolyTime (F := ZMod p))
  have hp:=MachineComposition.comp ho (productFirstTotalComputableInPolyTime (WitnessSearchMachine.outputEncoding (D := ZMod p))
    (FiniteFieldBasisMachine.basisEncoding (F := ZMod p)))
  exact MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool (FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)))

noncomputable def needsCut (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : State p × References (D := D)) : Bool :=
  CurrentAffineLearningMachine.needsCut (LinearTemplateFibreMachine.test p w hm R solve) (context p input)

noncomputable def needsCutComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) finEncodingBoolBool (needsCut p w hm R solve) :=
  MachineComposition.comp (contextComputableInPolyTime p)
    (CurrentAffineLearningMachine.needsCutComputableInPolyTime (LinearTemplateFibreMachine.referencesEncoding (D := D)) _
      (LinearTemplateFibreMachine.testComputableInPolyTime p w hm R solve hsolve))

noncomputable def transportInput (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : State p × References (D := D)) :
    AffineEquationTransportMachine.Input (F := ZMod p) :=
  CurrentAffineLearningMachine.transportInput alphabet (LinearTemplateFibreMachine.test p w hm R solve) (context p input)

noncomputable def transportInputComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (AffineEquationTransportMachine.inputEncoding (F := ZMod p))
      (transportInput p w hm R alphabet solve) :=
  MachineComposition.comp (contextComputableInPolyTime p)
    (CurrentAffineLearningMachine.transportInputComputableInPolyTime (LinearTemplateFibreMachine.referencesEncoding (D := D)) alphabet _
      (LinearTemplateFibreMachine.testComputableInPolyTime p w hm R solve hsolve))

noncomputable def advance (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : State p × References (D := D)) :
    Bool × (State p × AffineEquationStepMachine.AffineOutput (F := ZMod p)) :=
  AffineEquationStepMachine.run (input.1,transportInput p w hm R alphabet solve input)

noncomputable def advanceComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (AffineEquationStepMachine.resultEncoding (F := ZMod p))
      (advance p w hm R alphabet solve) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime (AffineEquationStepMachine.stateEncoding (F := ZMod p))
      (LinearTemplateFibreMachine.referencesEncoding (D := D))) (transportInputComputableInPolyTime p w hm R alphabet solve hsolve))
    (AffineEquationStepMachine.computableInPolyTime (F := ZMod p))

noncomputable def run (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : State p × References (D := D)) :
    Bool × (Bool × (Bool × (State p × AffineEquationStepMachine.AffineOutput (F := ZMod p)))) :=
  (oldGaussian p input,(needsCut p w hm R solve input,advance p w hm R alphabet solve input))

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (resultEncoding p) (run p w hm R alphabet solve) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator (oldGaussianComputableInPolyTime p)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator (needsCutComputableInPolyTime p w hm R solve hsolve)
      (advanceComputableInPolyTime p w hm R alphabet solve hsolve))

theorem current_point_length (state : State p) : (current p state).1.length=state.1.length := by
  change (FiniteFieldPinMachine.findSolution state).2.length=_
  exact FiniteFieldPinMachine.findSolution_length state

theorem next_encoded_length (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : State p × References (D := D)) :
    ((AffineEquationStepMachine.stateEncoding (F := ZMod p)).encode (advance p w hm R alphabet solve input).2.1).length=
      ((AffineEquationStepMachine.stateEncoding (F := ZMod p)).encode input.1).length+2*input.1.1.length+3 := by
  change ((AffineEquationStepMachine.stateEncoding (F := ZMod p)).encode
    (AffineEquationStepMachine.nextState (input.1,transportInput p w hm R alphabet solve input))).length=_
  rw [AffineEquationStepMachine.nextState_encoded_length]
  have hp : (transportInput p w hm R alphabet solve input).1.length=input.1.1.length:=current_point_length p input.1
  rw [hp]

end ImpDichotomy.Complexity.CurrentPrimeLearningStepMachine

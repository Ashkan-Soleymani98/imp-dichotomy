import ImpDichotomy.Complexity.MachineIndependentCoordinateLearning
import ImpDichotomy.Complexity.PrimeSelectedCoordinateQueries
import ImpDichotomy.Complexity.MachineActiveLinearCoordinateNames

/-! # Actual nonlinked prime-image equation-learning program

All scalar queries are compiled into original-name quotient pins, actual
component propagation and strictly smaller component CSP calls. The only
program supplied by the caller is the actual lower-level CSP solver.
-/

namespace ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

open Turing Computability MachineComposition Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev Name := PrimeCoordinatePinMachine.Name
abbrev State := IndependentCoordinateMachine.State (K := Name) (F := ZMod p)
  (C := ScopedInstanceMachine.Data (D := D))
def encoding := ProductMachine.encoding (FoldMachine.listEncoding PrimeCoordinatePinMachine.nameEncoding)
  (ScopedInstanceMachine.encoding (D := D))
def stateEncoding := IndependentCoordinateMachine.stateEncoding (F := ZMod p)
  PrimeCoordinatePinMachine.nameEncoding (ScopedInstanceMachine.encoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (stateEncoding (D := D) p)

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : List Name×ScopedInstanceMachine.Data (D := D)) : Bool×State (D := D) p :=
  IndependentCoordinateMachine.checkedRun alphabet (NonlinkedPartialCoordinateMachine.primeQuery p w hm solve) data

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D) p) (run p w hm alphabet solve) := by
  exact IndependentCoordinateMachine.checkedRunComputableInPolyTime
    PrimeCoordinatePinMachine.nameEncoding (ScopedInstanceMachine.encoding (D := D)) alphabet
    (NonlinkedPartialCoordinateMachine.primeQuery p w hm solve)
    (NonlinkedPartialCoordinateMachine.primeQueryComputableInPolyTime p w hm solve hsolve)

theorem empty_names (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    run p w hm alphabet solve ([],raw)=
      (NonlinkedPartialCoordinateMachine.primeQuery p w hm solve ([],raw),([],([],raw))) :=
  IndependentCoordinateMachine.checkedRun_empty_names alphabet _ raw

noncomputable def runAll (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    Bool×State (D := D) p :=
  run p w hm alphabet solve (ActiveLinearCoordinateNameMachine.names w hm p raw,raw)

noncomputable def runAllComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D) p)
      (runAll p w hm alphabet solve) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (ActiveLinearCoordinateNameMachine.computableInPolyTime w hm p)
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (computableInPolyTime p w hm alphabet solve hsolve)

end ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

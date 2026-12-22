import ImpDichotomy.Complexity.MachineMaintainedLinearRound
import ImpDichotomy.Complexity.NonlinkedRootCorrectness

/-!
# Actual linked/nonlinked dispatch at the final maximal query

The selector examines the same literal first-representative query used by
the learning round. A nonlinked result requests the independent-prefix
branch and suppresses the single-hyperplane cut output. This dispatch stage
does not provide the independent-prefix learner or classify a nonlinked
image as one hyperplane.
-/

namespace ImpDichotomy.Complexity.MaintainedLearningBranchMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Input := MaintainedEquationChartMachine.Input (D := D)
abbrev encoding := MaintainedEquationChartMachine.encoding (D := D)
def resultEncoding := ProductMachine.encoding finEncodingBoolBool MaintainedMixedCutMachine.resultEncoding

noncomputable def selection (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : Bool×ℕ :=
  NonlinkedRootMachine.select (MaintainedLinearRoundMachine.query w hm R solve input)

noncomputable def selectionComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (ProductMachine.encoding finEncodingBoolBool finEncodingNatBool) (selection w hm R solve) :=
  MachineComposition.comp (MaintainedLinearRoundMachine.queryComputableInPolyTime w hm R solve hsolve)
    (NonlinkedRootMachine.computableInPolyTime (D := D))

noncomputable def isNonlinked (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : Bool :=
  (selection w hm R solve input).1

noncomputable def isNonlinkedComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding finEncodingBoolBool (isNonlinked w hm R solve) :=
  MachineComposition.comp (selectionComputableInPolyTime w hm R solve hsolve)
    (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)

noncomputable def linkedCut (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :=
  if isNonlinked w hm R solve input then (false,(0,(0,[]))) else
    MaintainedMixedStepMachine.cut w hm solve (MaintainedLinearRoundMachine.stepInput w hm R solve input)

noncomputable def linkedCutComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding MaintainedMixedCutMachine.resultEncoding (linkedCut w hm R solve) := by
  have hc := MachineComposition.comp (MaintainedLinearRoundMachine.stepInputComputableInPolyTime w hm R solve hsolve)
    (MaintainedMixedStepMachine.cutComputableInPolyTime w hm solve hsolve)
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    (isNonlinkedComputableInPolyTime w hm R solve hsolve)
    (constantEncodedComputableInPolyTime encoding MaintainedMixedCutMachine.resultEncoding (false,(0,(0,[])))) hc

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :=
  (isNonlinked w hm R solve input,linkedCut w hm R solve input)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding resultEncoding (run w hm R solve) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator (isNonlinkedComputableInPolyTime w hm R solve hsolve)
    (linkedCutComputableInPolyTime w hm R solve hsolve)

theorem nonlinked_suppresses_cut (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : isNonlinked w hm R solve input=true) :
    linkedCut w hm R solve input=(false,(0,(0,[]))) := by simp only [linkedCut,h,if_true]

theorem selection_false_iff_linked {n : ℕ} (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (Q : CSP.ScopedInstance (Fin n) D) (hQ : Q.IsOneConsistent)
    (hquery : ScopedInstanceMachine.Represents Q (MaintainedLinearRoundMachine.query w hm R solve input)) :
    isNonlinked w hm R solve input=false ↔ Q.IsLinked :=
  NonlinkedRootMachine.select_false_iff_linked Q hQ _ hquery

theorem selected_cut_requires_linked {n : ℕ} (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (Q : CSP.ScopedInstance (Fin n) D) (hQ : Q.IsOneConsistent)
    (hquery : ScopedInstanceMachine.Represents Q (MaintainedLinearRoundMachine.query w hm R solve input))
    (hselected : (linkedCut w hm R solve input).1=true) : Q.IsLinked := by
  apply (selection_false_iff_linked w hm R solve input Q hQ hquery).mp
  cases h : isNonlinked w hm R solve input
  · rfl
  · rw [nonlinked_suppresses_cut w hm R solve input h] at hselected
    cases hselected

end ImpDichotomy.Complexity.MaintainedLearningBranchMachine

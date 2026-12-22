import ImpDichotomy.Complexity.MachineImageLearningTerminal
import ImpDichotomy.Complexity.NonlinearWeakerOutputGuards
import ImpDichotomy.Complexity.MachineScopedSmallDomains
import ImpDichotomy.Complexity.MachineScopedSolverUnrolling

set_option maxHeartbeats 0

/-! # Concrete finite Taylor-CSP solver body

The body dispatches small-domain inputs, performs the actual combined
nonlinear/weaker preprocessing, rejects its reported failures, handles
newly small domains, and executes the two-branch image-learning terminal.
The finite recursion compiler receives this literal program body. Its
remaining local correctness obligation is separate from the runtime proof.
-/

namespace ImpDichotomy.Complexity.TaylorSolverBodyMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k m R : ℕ}

noncomputable def afterPreprocessing (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  ScopedSmallDomainsMachine.withBase (ImageLearningTerminalMachine.decision w hm R child) raw

noncomputable def afterPreprocessingComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool
      (afterPreprocessing (R := R) w hm child) :=
  ScopedSmallDomainsMachine.withBaseComputableInPolyTime _
    (ImageLearningTerminalMachine.decisionComputableInPolyTime w hm R child hchild)

noncomputable def large (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  let output := NonlinearWeakerPreprocessingMachine.run (R := R) domain w child raw
  if output.1 then false else afterPreprocessing (R := R) w hm child output.2.2

noncomputable def largeComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool
      (large (R := R) domain w hm child) := by
  let er := ScopedInstanceMachine.encoding (D := D)
  let et := ProductMachine.encoding finEncodingBoolBool er
  have hp := NonlinearWeakerPreprocessingMachine.computableInPolyTime (R := R) domain w child hchild
  have hr := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have ht := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool et)
  have hraw := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool er)
  have hy := constantEncodedComputableInPolyTime er finEncodingBoolBool false
  have hn := MachineComposition.comp hraw (afterPreprocessingComputableInPolyTime (R := R) w hm child hchild)
  simpa only [large,Function.comp_def] using ConditionalMachine.branchComputableInPolyTime _ _
    ProductMachine.Symbol.separator hr hy hn

noncomputable def body (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) : ScopedInstanceMachine.Data (D := D)→Bool :=
  ScopedSmallDomainsMachine.withBase (large (R := R) domain w hm child)

noncomputable def computableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool
      (body (R := R) domain w hm child) :=
  ScopedSmallDomainsMachine.withBaseComputableInPolyTime _
    (largeComputableInPolyTime (R := R) domain w hm child hchild)

noncomputable def layer (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m) : ScopedSolverRecursion.Layer D where
  body := body (R := R) domain w hm
  compile := computableInPolyTime (R := R) domain w hm

noncomputable def solve (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    ScopedInstanceMachine.Data (D := D)→Bool :=
  ScopedSolverRecursion.solve R (layer (R := R) domain w hm)

noncomputable def compiled (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool
      (solve (R := R) domain w hm) :=
  ScopedSolverRecursion.compiledSolver R (layer (R := R) domain w hm)

end ImpDichotomy.Complexity.TaylorSolverBodyMachine

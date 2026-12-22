import ImpDichotomy.Complexity.MaintainedLearningStorePreservation

/-!
# Selected-cut soundness before testing the appended matrix

The source theorem must justify a selected cut before the new Gaussian
feasibility flag is known. This stronger contract covers both continuing
rounds and the terminal case in which the appended equations are infeasible.
It remains a property to prove for the appropriate linked/nonlinked source
branch, never a consequence of arbitrary Boolean oracle answers.
-/

namespace ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

local instance selectedPrimeFact (q : primePalette w hm) : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

def SelectedCutSound (R : ℕ) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows) : Prop :=
  (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true →
  MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false →
  let input := MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)
  (MaintainedMixedStepMachine.cut w hm solve input).1=true →
  ∀q : primePalette w hm,(MaintainedMixedStepMachine.cut w hm solve input).2.1=q.val →
    ∀v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw,
      FiniteFieldColumnElimination.Holds
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)
          (MaintainedMixedStepMachine.cut w hm solve input).2) (v q)

theorem SelectedCutSound.actualCutSound (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows)
    (h : SelectedCutSound w hm P hclosed hne raw hraw R solve rows) :
    ActualCutSound w hm P hclosed hne raw hraw R solve rows := by
  intro hgo
  dsimp only
  intro q hselected htag
  obtain ⟨hold,hfull,_,_⟩ := (MaintainedLinearIterationMachine.go_spec w hm R solve (rows,raw)).mp hgo
  exact h hold hfull hselected q htag

theorem selected_rows_retains (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hsound : SelectedCutSound w hm P hclosed hne raw hraw R solve rows)
    (hold : (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true)
    (hfull : MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false)
    (hselected : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=true) :
    Retains w hm P hclosed hne raw hraw
      (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.2.1.1 := by
  let input := MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)
  obtain ⟨q,htag,hothers⟩ := MaintainedMixedStepMachine.selected_step_other_primes w hm solve input hselected
  have hnext := MaintainedMixedStepMachine.next_of_selected w hm solve input hselected
  change Retains w hm P hclosed hne raw hraw (MaintainedMixedStepMachine.next w hm solve input).1
  rw [hnext]
  exact append_retains w hm P hclosed hne raw hraw rows q _ htag hrows (hsound hold hfull hselected q htag)

theorem selected_new_infeasible_implies_unsatisfiable (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hsound : SelectedCutSound w hm P hclosed hne raw hraw R solve rows)
    (hold : (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true)
    (hfull : MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false)
    (hselected : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=true)
    (hnew : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.2.2.1=false) :
    ¬P.Solutions.Nonempty := by
  let nextStore := (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.2.1
  have href : nextStore.2=raw := MaintainedMixedStepMachine.next_reference w hm solve _
  have hpair : nextStore=(nextStore.1,raw) := Prod.ext rfl href
  have hret := selected_rows_retains w hm P hclosed hne raw hraw solve rows hrows hsound hold hfull hselected
  have hfailure : (MaintainedEquationChartMachine.run w hm (nextStore.1,raw)).1=false := by
    change (MaintainedEquationChartMachine.run w hm nextStore).1=false at hnew
    rwa [hpair] at hnew
  exact infeasible_implies_unsatisfiable w hm P hclosed hne raw hraw nextStore.1 hret hfailure

end ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

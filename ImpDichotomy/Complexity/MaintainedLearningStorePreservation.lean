import ImpDichotomy.Complexity.MaintainedSourceEquationInvariant
import ImpDichotomy.Complexity.LinearLearningTerminalSoundness

/-!
# Literal cut-append and loop adapters for original-image preservation

The only new mathematical premise is soundness of the actual selected cut
on the original solution image. This is a property of the concrete learner
and source CSP, not a runtime oracle. The actual program and its polynomial
execution bound are unconditional once its smaller-call machine is supplied.
-/

namespace ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

local instance preservationPrimeFact (q : primePalette w hm) : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

def ActualCutSound (R : ℕ) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows) : Prop :=
  MaintainedLinearIterationMachine.go w hm R solve (rows,raw)=true →
  let input := MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)
  ∀q : primePalette w hm,(MaintainedMixedStepMachine.cut w hm solve input).1=true →
    (MaintainedMixedStepMachine.cut w hm solve input).2.1=q.val →
    ∀v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw,
      FiniteFieldColumnElimination.Holds
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)
          (MaintainedMixedStepMachine.cut w hm solve input).2) (v q)

theorem next_retains (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hcut : ActualCutSound w hm P hclosed hne raw hraw R solve rows) :
    Retains w hm P hclosed hne raw hraw (MaintainedLinearIterationMachine.next w hm R solve (rows,raw)).1 := by
  unfold MaintainedLinearIterationMachine.next
  split_ifs with hg
  · have hs := ((MaintainedLinearIterationMachine.go_spec w hm R solve (rows,raw)).mp hg).2.2.1
    let input := MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)
    obtain ⟨q,htag,hothers⟩ := MaintainedMixedStepMachine.selected_step_other_primes w hm solve input hs
    have hnext := MaintainedMixedStepMachine.next_of_selected w hm solve input hs
    change Retains w hm P hclosed hne raw hraw (MaintainedMixedStepMachine.next w hm solve input).1
    rw [hnext]
    exact append_retains w hm P hclosed hne raw hraw rows q _ htag hrows (hcut hg q hs htag)
  · exact hrows

def StateRetains (state : MaintainedLinearIterationMachine.State (D := D)) : Prop :=
  state.2.2=raw ∧ Retains w hm P hclosed hne raw hraw state.2.1

theorem advance_retains (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hcut : ∀rows,Retains w hm P hclosed hne raw hraw rows → ActualCutSound w hm P hclosed hne raw hraw R solve rows)
    (a : Unit) (state : MaintainedLinearIterationMachine.State (D := D))
    (hstate : StateRetains w hm P hclosed hne raw hraw state) :
    StateRetains w hm P hclosed hne raw hraw (MaintainedLinearIterationMachine.advance w hm R solve (a,state)) := by
  rcases state with ⟨flag,rows,reference⟩
  rcases hstate with ⟨href,hrows⟩
  dsimp only at href
  subst reference
  refine ⟨MaintainedLinearIterationMachine.advance_reference w hm R solve a _,?_⟩
  unfold MaintainedLinearIterationMachine.advance
  split
  · exact next_retains w hm P hclosed hne raw hraw solve rows hrows (hcut rows hrows)
  · exact hrows

theorem fold_retains (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hcut : ∀rows,Retains w hm P hclosed hne raw hraw rows → ActualCutSound w hm P hclosed hne raw hraw R solve rows)
    (xs : List Unit) (state : MaintainedLinearIterationMachine.State (D := D))
    (hstate : StateRetains w hm P hclosed hne raw hraw state) :
    StateRetains w hm P hclosed hne raw hraw
      (FoldMachine.fold (MaintainedLinearIterationMachine.advance w hm R solve) xs state) := by
  induction xs generalizing state with
  | nil => exact hstate
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    exact ih _ (advance_retains w hm P hclosed hne raw hraw solve hcut a state hstate)

theorem run_retains (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hcut : ∀rows,Retains w hm P hclosed hne raw hraw rows → ActualCutSound w hm P hclosed hne raw hraw R solve rows)
    (rows : MaintainedEquationChartMachine.Rows) (hrows : Retains w hm P hclosed hne raw hraw rows) :
    Retains w hm P hclosed hne raw hraw (MaintainedLinearIterationMachine.run w hm R solve (rows,raw)).2.1 := by
  have hi : StateRetains w hm P hclosed hne raw hraw (MaintainedLinearIterationMachine.setup w hm (rows,raw)).2 := ⟨rfl,hrows⟩
  exact (fold_retains w hm P hclosed hne raw hraw solve hcut _ _ hi).2

theorem initial_run_retains (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hcut : ∀rows,Retains w hm P hclosed hne raw hraw rows → ActualCutSound w hm P hclosed hne raw hraw R solve rows) :
    Retains w hm P hclosed hne raw hraw (LinearLearningTerminalMachine.state w hm R solve raw).2.1 :=
  run_retains w hm P hclosed hne raw hraw solve hcut _ (initial_retains w hm P hclosed hne raw hraw hbound htables)

end ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

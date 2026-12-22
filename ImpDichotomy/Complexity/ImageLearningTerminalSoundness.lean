import ImpDichotomy.Complexity.MachineImageLearningTerminal
import ImpDichotomy.Complexity.LinearLearningTerminalSoundness
import ImpDichotomy.Complexity.NonlinearWeakerState

/-! # Sound acceptance of the actual two-branch terminal solver

The final base-chart probe is a genuine strictly smaller fibre query.
Thus acceptance supplies an original solution independently of how many
equations either branch learned or whether all original solutions survived.
-/

namespace ImpDichotomy.Complexity.ImageLearningTerminalMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem decision_sound (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hdecision : decision w hm R solve raw=true) : P.Solutions.Nonempty := by
  have hfull := ((decision_eq_true_iff w hm R solve raw).mp hdecision).2
  change CrucialFibreCoverageMachine.full solve
    (MaintainedLinearChartMachine.namedProbes w hm
      (MaintainedEquationChartMachine.charts w hm (state w hm R solve raw).2,(state w hm R solve raw).2.2),
        (state w hm R solve raw).2.2)=true at hfull
  rw [state_reference] at hfull
  exact LinearLearningTerminalMachine.full_implies_source_satisfiable w hm hw P hclosed hne hbound htables
    hmax hproper raw hraw _ solve hIH hfull

theorem decision_sound_of_terminal (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hdecision : decision w hm R solve raw=true) : P.Solutions.Nonempty :=
  decision_sound w hm hw P hclosed hterm.1.2.2.2.1 hbound htables hmax hterm.1.2.2.2.2.2.2 raw hraw solve hIH hdecision

end ImpDichotomy.Complexity.ImageLearningTerminalMachine

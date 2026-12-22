import ImpDichotomy.Complexity.MachineLinearLearningTerminal
import ImpDichotomy.Complexity.MaintainedLinearFibreCorrectness

/-!
# Acceptance of the actual terminal learning program gives an original solution

The base chart probe is always tested. Its literal class fibre is strictly
smaller under the actual proper-kernel guard, so genuine smaller-call
correctness already gives a source solution. This direction needs no claim
that a quotient solution lifts, or that learned rows preserve all solutions.
-/

namespace ImpDichotomy.Complexity.LinearLearningTerminalMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem full_implies_source_satisfiable (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : MaintainedLinearChartMachine.Data) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hfull : CrucialFibreCoverageMachine.full solve (MaintainedLinearChartMachine.namedProbes w hm (charts,raw),raw)=true) :
    P.Solutions.Nonempty := by
  have h := (MaintainedLinearChartMachine.full_correct_of_smaller w hm hw P hclosed hne P.constraints P.scopes_subset
    hbound htables hmax hproper raw raw hraw hraw charts solve hIH).mp hfull
  obtain ⟨ψ,hψ,hclasses⟩ := h LinearAffineProbeMachine.base List.mem_cons_self
  exact ⟨ψ,hψ⟩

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
  exact full_implies_source_satisfiable w hm hw P hclosed hne hbound htables hmax hproper raw hraw _ solve hIH hfull

end ImpDichotomy.Complexity.LinearLearningTerminalMachine

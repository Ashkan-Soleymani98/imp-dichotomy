import ImpDichotomy.Complexity.MachineInitialLinearCharts

/-! # Initial maintained-chart coverage agrees with the checked quotient test -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem initial_full_correct (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    CrucialFibreCoverageMachine.full solve (namedProbes w hm (initialCharts w hm R raw,raw),raw)=true ↔
      LinearSolutionImage.AllQuotientRealized w P := by
  rw [full_initialCharts]
  exact LinearSolutionImage.checkAll_correct w hm P hclosed hne raw hraw hw hbound htables hmax hproper hgaussian solve hIH

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

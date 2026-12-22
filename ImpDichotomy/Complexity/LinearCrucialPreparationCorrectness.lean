import ImpDichotomy.Complexity.MachineLinearCrucialPreparation

/-! # Sound terminal outcomes of actual initial linear preparation -/

namespace ImpDichotomy.Complexity.LinearCrucialPreparationMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem gaussian_failure_unsatisfiable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (h : (run w hm R solve raw).1=false) :
    ¬P.Solutions.Nonempty := by
  rintro ⟨ψ,hψ⟩
  have hq : (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty :=
    ⟨_,LinearQuotientMachine.quotient_solution_map w P hclosed ψ hψ⟩
  have hg := (ActiveMixedLinearOutputMachine.success_iff w hm P hclosed hbound htables raw hraw).mpr hq
  have hf : (ActiveMixedLinearOutputMachine.run w hm R raw).1=false := h
  rw [hf] at hg
  cases hg

theorem full_success_satisfiable (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hgauss : (run w hm R solve raw).1=true) (hfull : (run w hm R solve raw).2.1=true) :
    P.Solutions.Nonempty := by
  have hg : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true := hgauss
  have hf : CrucialFibreCoverageMachine.full solve
      (MaintainedLinearChartMachine.namedProbes w hm (MaintainedLinearChartMachine.initialCharts w hm R raw,raw),raw)=true := hfull
  have hall := (MaintainedLinearChartMachine.initial_full_correct w hm hw P hclosed hne hbound htables
    hmax hproper raw hraw hg solve hIH).mp hf
  obtain ⟨φ,hφ⟩ := (ActiveMixedLinearOutputMachine.success_iff w hm P hclosed hbound htables raw hraw).mp hg
  obtain ⟨ψ,hψ,hcodes⟩ := hall φ hφ
  exact ⟨ψ,hψ⟩

end ImpDichotomy.Complexity.LinearCrucialPreparationMachine

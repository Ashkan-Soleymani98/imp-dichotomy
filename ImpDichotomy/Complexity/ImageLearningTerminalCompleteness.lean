import ImpDichotomy.Complexity.MaintainedImageIterationInvariant

/-!
# Completeness of the literal two-branch terminal decision

The concrete round contract is kept explicit at this intermediate layer.
It must be discharged by the actual linked and nonlinked source theorems.
Retention makes every old matrix feasible on a source solution; genuine
summed-rank termination then rules out an untested continuation.
-/

namespace ImpDichotomy.Complexity.ImageLearningTerminalMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary
open MaintainedSourceEquationInvariant MaintainedImageSemantic

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem decision_complete_of_roundContract
    (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (hsat : P.Solutions.Nonempty) : decision w hm R solve raw=true := by
  let finalState := state w hm R solve raw
  let rows := finalState.2.1
  have href : finalState.2.2=raw := state_reference w hm R solve raw
  have hpair : finalState.2=(rows,raw) := Prod.ext rfl href
  have hret : Retains w hm P hclosed hne raw hraw rows :=
    MaintainedImageSemantic.initial_run_retains w hm P hclosed hne raw hraw hbound htables solve hc
  have hgauss : (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true := by
    have hg := allGaussian_of_solution w hm P hclosed hne raw hraw rows hret hsat
    have hf := (feasible_represents P raw hraw).mpr hne
    simp only [MaintainedEquationChartMachine.run,hf,hg,Bool.true_and]
  have hgo : MaintainedImageRoundMachine.go w hm R solve (rows,raw)=false := by
    have h := MaintainedImageSemantic.run_go_false w hm P hclosed hne raw hraw solve hc
      (MaintainedEquationChartMachine.initial w hm R raw).1
      (MaintainedSourceEquationInvariant.initial_retains w hm P hclosed hne raw hraw hbound htables)
    change MaintainedImageRoundMachine.go w hm R solve finalState.2=false at h
    rwa [hpair] at h
  have hfull : MaintainedLinearRoundMachine.full w hm solve (rows,raw)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro hf
    have hselected : (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).1=true := by
      apply Bool.eq_true_of_not_eq_false
      intro hs
      exact hc.absent rows hret hgauss hf hs hsat
    have hnew : (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).2.2=true := by
      apply Bool.eq_true_of_not_eq_false
      intro hn
      exact hc.infeasible rows hret hgauss hf hselected hn hsat
    have htrue := (MaintainedImageRoundMachine.go_spec w hm R solve (rows,raw)).mpr
      ⟨hgauss,hf,hselected,hnew⟩
    rw [hgo] at htrue
    cases htrue
  apply (decision_eq_true_iff w hm R solve raw).mpr
  change (MaintainedEquationChartMachine.run w hm finalState.2).1=true ∧
    MaintainedLinearRoundMachine.full w hm solve finalState.2=true
  rw [hpair]
  exact ⟨hgauss,hfull⟩

end ImpDichotomy.Complexity.ImageLearningTerminalMachine

import ImpDichotomy.Complexity.SelectedLinearCutSoundness

/-!
# Exact remaining semantic criteria for the concrete terminal decision

Selected-cut soundness is required before new-matrix feasibility. Absence
of an eligible cut has its own explicit rejection criterion. These source
properties must be proved for the appropriate linked/nonlinked learner;
the present module does not infer a single hyperplane for a nonlinked image.
No additional machine or runtime hypothesis is introduced.
-/

namespace ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

def NoEligibleSound (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (R : ℕ) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (rows : MaintainedEquationChartMachine.Rows) : Prop :=
  (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true →
  MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false →
  (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=false →
  ¬P.Solutions.Nonempty

end ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

namespace ImpDichotomy.Complexity.LinearLearningTerminalMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open MaintainedSourceEquationInvariant

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem decision_complete_of_selectedCutSound (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hcut : ∀rows,Retains w hm P hclosed hne raw hraw rows → SelectedCutSound w hm P hclosed hne raw hraw R solve rows)
    (habsent : ∀rows,Retains w hm P hclosed hne raw hraw rows → NoEligibleSound w hm P raw R solve rows)
    (hsat : P.Solutions.Nonempty) : decision w hm R solve raw=true := by
  let finalState := state w hm R solve raw
  let rows := finalState.2.1
  have href : finalState.2.2=raw := state_reference w hm R solve raw
  have hpair : finalState.2=(rows,raw) := Prod.ext rfl href
  have hactual : ∀rows,Retains w hm P hclosed hne raw hraw rows → ActualCutSound w hm P hclosed hne raw hraw R solve rows := by
    intro rows hr
    exact SelectedCutSound.actualCutSound w hm P hclosed hne raw hraw solve rows (hcut rows hr)
  have hret : Retains w hm P hclosed hne raw hraw rows :=
    initial_run_retains w hm P hclosed hne raw hraw hbound htables solve hactual
  have hgauss : (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true := by
    have hg := allGaussian_of_solution w hm P hclosed hne raw hraw rows hret hsat
    have hf := (feasible_represents P raw hraw).mpr hne
    simp only [MaintainedEquationChartMachine.run,hf,hg,Bool.true_and]
  have hgo : MaintainedLinearIterationMachine.go w hm R solve (rows,raw)=false := by
    have h := MaintainedLinearIterationMachine.run_go_false w hm R solve
      (MaintainedEquationChartMachine.initial w hm R raw)
      (fun q=>columns_nodup_represents w hm q.val P raw hraw)
    change MaintainedLinearIterationMachine.go w hm R solve finalState.2=false at h
    rwa [hpair] at h
  have hfull : MaintainedLinearRoundMachine.full w hm solve (rows,raw)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro hf
    have hselected : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=true := by
      apply Bool.eq_true_of_not_eq_false
      intro hs
      exact habsent rows hret hgauss hf hs hsat
    have hnew : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.2.2.1=true := by
      apply Bool.eq_true_of_not_eq_false
      intro hn
      exact selected_new_infeasible_implies_unsatisfiable w hm P hclosed hne raw hraw solve rows hret
        (hcut rows hret) hgauss hf hselected hn hsat
    have htrue := (MaintainedLinearIterationMachine.go_spec w hm R solve (rows,raw)).mpr ⟨hgauss,hf,hselected,hnew⟩
    rw [hgo] at htrue
    cases htrue
  apply (decision_eq_true_iff w hm R solve raw).mpr
  change (MaintainedEquationChartMachine.run w hm finalState.2).1=true ∧
    MaintainedLinearRoundMachine.full w hm solve finalState.2=true
  rw [hpair]
  exact ⟨hgauss,hfull⟩

theorem decision_correct_of_selectedCutSound (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hcut : ∀rows,Retains w hm P hclosed hne raw hraw rows → SelectedCutSound w hm P hclosed hne raw hraw R solve rows)
    (habsent : ∀rows,Retains w hm P hclosed hne raw hraw rows → NoEligibleSound w hm P raw R solve rows) :
    decision w hm R solve raw=true ↔ P.Solutions.Nonempty :=
  ⟨decision_sound w hm hw P hclosed hne hbound htables hmax hproper raw hraw solve hIH,
    decision_complete_of_selectedCutSound w hm P hclosed hne hbound htables raw hraw solve hcut habsent⟩

end ImpDichotomy.Complexity.LinearLearningTerminalMachine

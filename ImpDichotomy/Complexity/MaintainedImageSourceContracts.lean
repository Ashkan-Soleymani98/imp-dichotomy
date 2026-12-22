import ImpDichotomy.Complexity.MaintainedImageLinkedContracts
import ImpDichotomy.Complexity.NonlinkedLearningStepCorrectness

/-!
# The actual source CSP discharges every unified round obligation

The literal branch selector chooses between the checked linked-prime
source theorem and the actual nonlinked full-image theorem. No cut,
equation-image, preservation or rank-descent hypothesis is supplied.
-/

namespace ImpDichotomy.Complexity.MaintainedImageSemantic

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary
open MaintainedSourceEquationInvariant

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

private theorem candidate_eq_nonlinked
    (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (store : MaintainedEquationChartMachine.Input (D := D))
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve store=true) :
    MaintainedImageRoundMachine.candidate w hm R solve store=
      MaintainedImageRoundMachine.nonlinked w hm R solve store := by
  change (if MaintainedLearningBranchMachine.isNonlinked w hm R solve store then
    MaintainedImageRoundMachine.nonlinked w hm R solve store else
    MaintainedImageRoundMachine.linked w hm R solve store)=_
  exact if_pos hbranch

private theorem next_eq_nonlinked_store
    (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (store : MaintainedEquationChartMachine.Input (D := D))
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve store=true)
    (hg : MaintainedImageRoundMachine.go w hm R solve store=true) :
    MaintainedImageRoundMachine.next w hm R solve store=
      (NonlinkedLearningStepMachine.run w hm solve
        (store,MaintainedLinearRoundMachine.query w hm R solve store)).2.1 := by
  change (if MaintainedImageRoundMachine.go w hm R solve store then
    (MaintainedImageRoundMachine.candidate w hm R solve store).2.1 else store)=_
  rw [if_pos hg,candidate_eq_nonlinked w hm solve store hbranch]
  rfl

theorem roundContract_of_terminal
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    RoundContract w hm P hclosed hterm.1.2.2.2.1 raw hraw R solve := by
  have htables' : ∀c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)) := htables
  refine ⟨?_,?_,?_,?_⟩
  · intro rows hrows hg
    by_cases hb : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=true
    · have hbad := ((MaintainedImageRoundMachine.go_spec w hm R solve (rows,raw)).mp hg).2.1
      rw [next_eq_nonlinked_store w hm solve (rows,raw) hb hg]
      exact NonlinkedLearningStepMachine.actual_batch_retains w hm hw.1.1 P hclosed hbound htables' hterm hmax
        raw hraw solve hIH rows hbad hb hrows
    · have hbfalse := Bool.eq_false_iff.mpr hb
      exact (linked_round_source w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH rows hrows hbfalse).1 hg
  · intro rows hrows hg
    by_cases hb : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=true
    · obtain ⟨hold,hbad,hflag,hnew⟩ := (MaintainedImageRoundMachine.go_spec w hm R solve (rows,raw)).mp hg
      rw [candidate_eq_nonlinked w hm solve (rows,raw) hb] at hflag hnew
      have hi : (NonlinkedImageEquationMachine.run w hm solve
          (MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).1=true := by
        simpa only [MaintainedImageRoundMachine.nonlinked,NonlinkedLearningStepMachine.run,
          NonlinkedLearningStepMachine.learned,MaintainedLinearRoundMachine.stepInput] using hflag
      have hn : (NonlinkedLearningStepMachine.run w hm solve
          ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.2.1=true := by
        simpa only [MaintainedImageRoundMachine.nonlinked,MaintainedLinearRoundMachine.stepInput] using hnew
      rw [next_eq_nonlinked_store w hm solve (rows,raw) hb hg]
      exact NonlinkedLearningStepMachine.actual_rank_decreases w hm hw.1.1 P hclosed hbound htables' hterm hmax
        raw hraw solve hIH rows hbad hb hold hi hn
    · have hbfalse := Bool.eq_false_iff.mpr hb
      exact (linked_round_source w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH rows hrows hbfalse).2.1 hg
  · intro rows hrows hold hbad hflag
    by_cases hb : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=true
    · rw [candidate_eq_nonlinked w hm solve (rows,raw) hb] at hflag
      have hi : (NonlinkedImageEquationMachine.run w hm solve
          (MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).1=false := by
        simpa only [MaintainedImageRoundMachine.nonlinked,NonlinkedLearningStepMachine.run,
          NonlinkedLearningStepMachine.learned,MaintainedLinearRoundMachine.stepInput] using hflag
      exact NonlinkedLearningStepMachine.actual_image_failure_implies_unsatisfiable w hm hw.1.1 P hclosed hbound
        htables' hterm hmax raw hraw solve hIH rows hbad hb hi
    · have hbfalse := Bool.eq_false_iff.mpr hb
      exact (linked_round_source w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH rows hrows hbfalse).2.2.1
        hold hbad hflag
  · intro rows hrows hold hbad hflag hnew
    by_cases hb : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=true
    · rw [candidate_eq_nonlinked w hm solve (rows,raw) hb] at hnew
      have hn : (NonlinkedLearningStepMachine.run w hm solve
          ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.2.1=false := by
        simpa only [MaintainedImageRoundMachine.nonlinked,MaintainedLinearRoundMachine.stepInput] using hnew
      exact NonlinkedLearningStepMachine.actual_new_infeasible_implies_unsatisfiable w hm hw.1.1 P hclosed hbound
        htables' hterm hmax raw hraw solve hIH rows hbad hb hrows hn
    · have hbfalse := Bool.eq_false_iff.mpr hb
      exact (linked_round_source w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH rows hrows hbfalse).2.2.2
        hold hbad hflag hnew

end ImpDichotomy.Complexity.MaintainedImageSemantic

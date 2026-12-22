import ImpDichotomy.Complexity.MaintainedImageIterationInvariant
import ImpDichotomy.Complexity.MaintainedLinkedBranchContracts

/-! # Actual linked-branch obligations of the unified image round -/

namespace ImpDichotomy.Complexity.MaintainedImageSemantic

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open MaintainedSourceEquationInvariant

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

private theorem next_eq_linked_store
    (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (store : MaintainedEquationChartMachine.Input (D := D))
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve store=false)
    (hg : MaintainedImageRoundMachine.go w hm R solve store=true) :
    MaintainedImageRoundMachine.next w hm R solve store=
      (MaintainedLinearRoundMachine.mixed w hm R solve store).2.2.1 := by
  change (if MaintainedImageRoundMachine.go w hm R solve store then
    (MaintainedImageRoundMachine.candidate w hm R solve store).2.1 else store)=_
  rw [if_pos hg]
  have hc : MaintainedImageRoundMachine.candidate w hm R solve store=
      MaintainedImageRoundMachine.linked w hm R solve store := by
    change (if MaintainedLearningBranchMachine.isNonlinked w hm R solve store then
      MaintainedImageRoundMachine.nonlinked w hm R solve store else
      MaintainedImageRoundMachine.linked w hm R solve store)=_
    rw [if_neg (by simpa only [hbranch,Bool.false_eq_true,not_false_eq_true])]
  rw [hc]
  rfl

theorem linked_round_source
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw rows)
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=false) :
    (MaintainedImageRoundMachine.go w hm R solve (rows,raw)=true →
      Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw
        (MaintainedImageRoundMachine.next w hm R solve (rows,raw)).1) ∧
    (MaintainedImageRoundMachine.go w hm R solve (rows,raw)=true →
      MaintainedEquationChartMachine.rank w hm (MaintainedImageRoundMachine.next w hm R solve (rows,raw))<
        MaintainedEquationChartMachine.rank w hm (rows,raw)) ∧
    ((MaintainedEquationChartMachine.run w hm (rows,raw)).1=true →
      MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false →
      (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).1=false → ¬P.Solutions.Nonempty) ∧
    ((MaintainedEquationChartMachine.run w hm (rows,raw)).1=true →
      MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false →
      (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).1=true →
      (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).2.2=false → ¬P.Solutions.Nonempty) := by
  obtain ⟨hcut,habsent⟩ := MaintainedLinkedCut.source_contracts_of_linked_branch w hm hw hr P hclosed hbound htables
    hterm hmax raw hraw solve hIH rows hrows hbranch
  have hcandidate : MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)=
      MaintainedImageRoundMachine.linked w hm R solve (rows,raw) := by
    simp only [MaintainedImageRoundMachine.candidate,hbranch,Bool.false_eq_true,if_false]
  refine ⟨?_,?_,?_,?_⟩
  · intro hg
    obtain ⟨hold,hbad,hselected,hnew⟩ := (MaintainedImageRoundMachine.go_spec w hm R solve (rows,raw)).mp hg
    rw [next_eq_linked_store w hm solve (rows,raw) hbranch hg]
    have hs : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=true := by
      simpa only [hcandidate,MaintainedImageRoundMachine.linked] using hselected
    exact selected_rows_retains w hm P hclosed hterm.1.2.2.2.1 raw hraw solve rows hrows hcut hold hbad hs
  · intro hg
    obtain ⟨hold,hbad,hselected,hnew⟩ := (MaintainedImageRoundMachine.go_spec w hm R solve (rows,raw)).mp hg
    rw [next_eq_linked_store w hm solve (rows,raw) hbranch hg]
    have hs : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=true := by
      simpa only [hcandidate,MaintainedImageRoundMachine.linked] using hselected
    have hn : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.2.2.1=true := by
      simpa only [hcandidate,MaintainedImageRoundMachine.linked] using hnew
    exact MaintainedLinearRoundMachine.selected_rank_drop w hm R solve (rows,raw)
      (fun q => columns_nodup_represents w hm q.val P raw hraw) hold hs hn
  · intro hold hbad hselected
    have hs : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=false := by
      simpa only [hcandidate,MaintainedImageRoundMachine.linked] using hselected
    exact habsent hold hbad hs
  · intro hold hbad hselected hnew
    have hs : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.1=true := by
      simpa only [hcandidate,MaintainedImageRoundMachine.linked] using hselected
    have hn : (MaintainedLinearRoundMachine.mixed w hm R solve (rows,raw)).2.2.2.1=false := by
      simpa only [hcandidate,MaintainedImageRoundMachine.linked] using hnew
    exact selected_new_infeasible_implies_unsatisfiable w hm P hclosed hterm.1.2.2.2.1 raw hraw solve rows
      hrows hcut hold hbad hs hn

end ImpDichotomy.Complexity.MaintainedImageSemantic

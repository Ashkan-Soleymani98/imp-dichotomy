import ImpDichotomy.Complexity.MachineImageLearningTerminal
import ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

/-!
# Semantic lifting for the actual two-branch maintained iteration

The intermediate contract refers only to literal outcomes of the concrete
round. It separates preservation, genuine summed-kernel rank descent and
the two pre-feasibility rejection cases. Actual linked/nonlinked source
theorems must construct this contract before an unconditional solver can
use the final loop theorem.
-/

namespace ImpDichotomy.Complexity.MaintainedImageSemantic

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary
open MaintainedSourceEquationInvariant

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

structure RoundContract (R : ℕ) (solve : ScopedInstanceMachine.Data (D := D) → Bool) : Prop where
  preserves : ∀ rows,Retains w hm P hclosed hne raw hraw rows →
    MaintainedImageRoundMachine.go w hm R solve (rows,raw)=true →
      Retains w hm P hclosed hne raw hraw (MaintainedImageRoundMachine.next w hm R solve (rows,raw)).1
  decreases : ∀ rows,Retains w hm P hclosed hne raw hraw rows →
    MaintainedImageRoundMachine.go w hm R solve (rows,raw)=true →
      MaintainedEquationChartMachine.rank w hm (MaintainedImageRoundMachine.next w hm R solve (rows,raw))<
        MaintainedEquationChartMachine.rank w hm (rows,raw)
  absent : ∀ rows,Retains w hm P hclosed hne raw hraw rows →
    (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true →
    MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false →
    (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).1=false → ¬P.Solutions.Nonempty
  infeasible : ∀ rows,Retains w hm P hclosed hne raw hraw rows →
    (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true →
    MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false →
    (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).1=true →
    (MaintainedImageRoundMachine.candidate w hm R solve (rows,raw)).2.2=false → ¬P.Solutions.Nonempty

def StateRetains (state : MaintainedImageIterationMachine.State (D := D)) : Prop :=
  state.2.2=raw ∧ Retains w hm P hclosed hne raw hraw state.2.1

theorem next_retains (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (rows : MaintainedEquationChartMachine.Rows) (hrows : Retains w hm P hclosed hne raw hraw rows) :
    Retains w hm P hclosed hne raw hraw (MaintainedImageRoundMachine.next w hm R solve (rows,raw)).1 := by
  by_cases hg : MaintainedImageRoundMachine.go w hm R solve (rows,raw)=true
  · exact hc.preserves rows hrows hg
  · simpa only [MaintainedImageRoundMachine.next,hg,Bool.false_eq_true,if_false] using hrows

theorem advance_retains (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (a : Unit) (state : MaintainedImageIterationMachine.State (D := D))
    (hstate : StateRetains w hm P hclosed hne raw hraw state) :
    StateRetains w hm P hclosed hne raw hraw (MaintainedImageIterationMachine.advance w hm R solve (a,state)) := by
  rcases state with ⟨flag,rows,reference⟩
  rcases hstate with ⟨href,hrows⟩
  dsimp only at href
  subst reference
  refine ⟨MaintainedImageIterationMachine.advance_reference w hm R solve a _,?_⟩
  unfold MaintainedImageIterationMachine.advance
  split
  · exact next_retains w hm P hclosed hne raw hraw solve hc rows hrows
  · exact hrows

theorem fold_retains (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (xs : List Unit) (state : MaintainedImageIterationMachine.State (D := D))
    (hstate : StateRetains w hm P hclosed hne raw hraw state) :
    StateRetains w hm P hclosed hne raw hraw
      (FoldMachine.fold (MaintainedImageIterationMachine.advance w hm R solve) xs state) := by
  induction xs generalizing state with
  | nil => exact hstate
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    exact ih _ (advance_retains w hm P hclosed hne raw hraw solve hc a state hstate)

theorem fold_stopped (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (xs : List Unit) (state : MaintainedImageIterationMachine.State (D := D)) (h : state.1=false) :
    FoldMachine.fold (MaintainedImageIterationMachine.advance w hm R solve) xs state=state := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [FoldMachine.fold_cons,MaintainedImageIterationMachine.advance,h,Bool.false_eq_true,if_false] using ih

theorem advance_live_rank_drop (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (a : Unit) (state : MaintainedImageIterationMachine.State (D := D))
    (hstate : StateRetains w hm P hclosed hne raw hraw state)
    (hlive : state.1=true) (hnext : (MaintainedImageIterationMachine.advance w hm R solve (a,state)).1=true) :
    MaintainedEquationChartMachine.rank w hm (MaintainedImageIterationMachine.advance w hm R solve (a,state)).2<
      MaintainedEquationChartMachine.rank w hm state.2 := by
  rcases state with ⟨flag,rows,reference⟩
  rcases hstate with ⟨href,hrows⟩
  dsimp only at href
  subst reference
  change flag=true at hlive
  have hg : MaintainedImageRoundMachine.go w hm R solve (rows,raw)=true := by
    simpa only [MaintainedImageIterationMachine.advance,hlive,if_true] using hnext
  simpa only [MaintainedImageIterationMachine.advance,hlive,if_true] using hc.decreases rows hrows hg

theorem fold_halts (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (xs : List Unit) (state : MaintainedImageIterationMachine.State (D := D))
    (hstate : StateRetains w hm P hclosed hne raw hraw state)
    (hbudget : MaintainedEquationChartMachine.rank w hm state.2<xs.length) :
    (FoldMachine.fold (MaintainedImageIterationMachine.advance w hm R solve) xs state).1=false := by
  induction xs generalizing state with
  | nil => simp only [List.length_nil] at hbudget; omega
  | cons a xs ih =>
    cases hlive : state.1
    · rw [fold_stopped w hm solve _ state hlive]
      exact hlive
    · rw [FoldMachine.fold_cons]
      cases hnext : (MaintainedImageIterationMachine.advance w hm R solve (a,state)).1
      · rw [fold_stopped w hm solve xs _ hnext]
        exact hnext
      · apply ih
        · exact advance_retains w hm P hclosed hne raw hraw solve hc a state hstate
        · have hd := advance_live_rank_drop w hm P hclosed hne raw hraw solve hc a state hstate hlive hnext
          simp only [List.length_cons] at hbudget
          omega

def StoppedValid (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (state : MaintainedImageIterationMachine.State (D := D)) : Prop :=
  state.1=false → MaintainedImageRoundMachine.go w hm R solve state.2=false

theorem advance_stoppedValid (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (a : Unit) (state : MaintainedImageIterationMachine.State (D := D))
    (h : StoppedValid (R := R) w hm solve state) :
    StoppedValid (R := R) w hm solve (MaintainedImageIterationMachine.advance w hm R solve (a,state)) := by
  cases hlive : state.1
  · simpa only [MaintainedImageIterationMachine.advance,hlive,Bool.false_eq_true,if_false] using h
  · intro hn
    have hg : MaintainedImageRoundMachine.go w hm R solve state.2=false := by
      simpa only [MaintainedImageIterationMachine.advance,hlive,if_true] using hn
    have hstore : MaintainedImageRoundMachine.next w hm R solve state.2=state.2 := by
      simp only [MaintainedImageRoundMachine.next,hg,Bool.false_eq_true,if_false]
    have heq : MaintainedImageIterationMachine.advance w hm R solve (a,state)=
        (MaintainedImageRoundMachine.go w hm R solve state.2,MaintainedImageRoundMachine.next w hm R solve state.2) := by
      simp only [MaintainedImageIterationMachine.advance,hlive,if_true]
    change MaintainedImageRoundMachine.go w hm R solve
      (MaintainedImageIterationMachine.advance w hm R solve (a,state)).2=false
    rw [heq,hstore]
    exact hg

theorem fold_stoppedValid (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (xs : List Unit) (state : MaintainedImageIterationMachine.State (D := D))
    (h : StoppedValid (R := R) w hm solve state) :
    StoppedValid (R := R) w hm solve (FoldMachine.fold (MaintainedImageIterationMachine.advance w hm R solve) xs state) := by
  induction xs generalizing state with
  | nil => exact h
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    exact ih _ (advance_stoppedValid (R := R) w hm solve a state h)

theorem run_retains (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (rows : MaintainedEquationChartMachine.Rows) (hrows : Retains w hm P hclosed hne raw hraw rows) :
    Retains w hm P hclosed hne raw hraw (MaintainedImageIterationMachine.run w hm R solve (rows,raw)).2.1 :=
  (fold_retains w hm P hclosed hne raw hraw solve hc _ (true,(rows,raw)) ⟨rfl,hrows⟩).2

theorem run_halts (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (rows : MaintainedEquationChartMachine.Rows) (hrows : Retains w hm P hclosed hne raw hraw rows) :
    (MaintainedImageIterationMachine.run w hm R solve (rows,raw)).1=false := by
  apply fold_halts w hm P hclosed hne raw hraw solve hc _ _ ⟨rfl,hrows⟩
  have hrank := MaintainedEquationChartMachine.rank_le_fixed_slots w hm (rows,raw)
  rw [MaintainedLinearIterationMachine.fuel_length]
  dsimp only [MaintainedLinearIterationMachine.slotsPerVariable]
  nlinarith

theorem run_go_false (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve)
    (rows : MaintainedEquationChartMachine.Rows) (hrows : Retains w hm P hclosed hne raw hraw rows) :
    MaintainedImageRoundMachine.go w hm R solve (MaintainedImageIterationMachine.run w hm R solve (rows,raw)).2=false := by
  have hi : StoppedValid (R := R) w hm solve (true,(rows,raw)) := by intro h; cases h
  exact (fold_stoppedValid (R := R) w hm solve _ _ hi) (run_halts w hm P hclosed hne raw hraw solve hc rows hrows)

theorem initial_run_retains (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hc : RoundContract w hm P hclosed hne raw hraw R solve) :
    Retains w hm P hclosed hne raw hraw (ImageLearningTerminalMachine.state w hm R solve raw).2.1 :=
  run_retains w hm P hclosed hne raw hraw solve hc _
    (MaintainedSourceEquationInvariant.initial_retains w hm P hclosed hne raw hraw hbound htables)

end ImpDichotomy.Complexity.MaintainedImageSemantic

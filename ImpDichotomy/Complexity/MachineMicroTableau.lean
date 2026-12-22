import ImpDichotomy.Complexity.MachineMicroLocalRules

/-!
# Genuine local tableaux of primitive verifier runs

A row has one control/state and bounded stack columns. The final column
is blank. Every next control/state and every nonboundary cell is checked
by a fixed local rule. Under the actual initial-height/time bound these
local checks characterize the entire actual primitive run, in both
directions; intermediate rows are not assumed to be real configurations.
-/

namespace ImpDichotomy.Complexity.TM2Micro

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {H T : ℕ}

structure Tableau (Γ : K → Type) (Λ σ : Type) (height time : ℕ) where
  state : Fin (time+1) → Option (TM2.Stmt Γ Λ σ) × σ
  column : Fin (time+1) → Fin (height+1) → ∀ k, Option (Γ k)

def Tableau.WellFormed (P : Tableau Γ Λ σ H T) (M : Λ → TM2.Stmt Γ Λ σ) : Prop :=
  (∀ t : Fin T, P.state t.succ = nextControlState M (P.state t.castSucc).1 (P.state t.castSucc).2
      (P.column t.castSucc 0)) ∧
  (∀ (t : Fin T) (i : Fin H), P.column t.succ i.castSucc =
    nextCells (P.state t.castSucc).1 (P.state t.castSucc).2 (decide (i.val = 0))
      (P.column t.castSucc ⟨i.val-1, by omega⟩) (P.column t.castSucc i.castSucc)
      (P.column t.castSucc ⟨i.val+1, by omega⟩)) ∧
  ∀ t, P.column t (Fin.last H) = fun _ => none

def Tableau.Initial (P : Tableau Γ Λ σ H T) (c : Cfg Γ Λ σ) : Prop :=
  P.state 0 = (c.l,c.var) ∧ ∀ i, P.column 0 i = cells c.stk i.val

def Tableau.Encodes (P : Tableau Γ Λ σ H T) (t : Fin (T+1)) (c : Cfg Γ Λ σ) : Prop :=
  P.state t = (c.l,c.var) ∧ ∀ i, P.column t i = cells c.stk i.val

theorem cells_blank_of_length (S : ∀ k, List (Γ k)) (i : ℕ) (h : ∀ k, (S k).length ≤ i) :
    cells S i = fun _ => none := by
  funext k
  exact List.getElem?_eq_none (h k)

def trajectory (M : Λ → TM2.Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (H T : ℕ) : Tableau Γ Λ σ H T where
  state t := ((run M t.val c).l,(run M t.val c).var)
  column t i := cells (run M t.val c).stk i.val

theorem trajectory_initial (M : Λ → TM2.Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (H T : ℕ) :
    (trajectory M c H T).Initial c := ⟨rfl,fun _ => rfl⟩

theorem trajectory_wellFormed (M : Λ → TM2.Stmt Γ Λ σ) (c : Cfg Γ Λ σ)
    (hheight : ∀ k, (c.stk k).length + T ≤ H) : (trajectory M c H T).WellFormed M := by
  constructor
  · intro t
    change (((run M (t.val+1) c).l),(run M (t.val+1) c).var) = _
    rw [run_succ']
    change ((step M (run M t.val c)).l,(step M (run M t.val c)).var) =
      nextControlState M (run M t.val c).l (run M t.val c).var (cells (run M t.val c).stk 0)
    rw [cells_zero_eq_heads, nextControlState_exact]
  · constructor
    · intro t i
      change cells (run M (t.val+1) c).stk i.val = _
      rw [run_succ', ← nextCells_exact M (run M t.val c) i.val]
      rfl
    · intro t
      change cells (run M t.val c).stk H = _
      apply cells_blank_of_length
      intro k
      exact (run_stack_height M t.val c k).trans (by have ht := t.isLt; have hk := hheight k; omega)

theorem Tableau.encodes_run (P : Tableau Γ Λ σ H T) (M : Λ → TM2.Stmt Γ Λ σ)
    (c : Cfg Γ Λ σ) (hheight : ∀ k, (c.stk k).length + T ≤ H)
    (hinit : P.Initial c) (hwell : P.WellFormed M) :
    ∀ t : Fin (T+1), P.Encodes t (run M t.val c) := by
  intro t
  induction t using Fin.induction with
  | zero => exact hinit
  | succ t ih =>
      rcases ih with ⟨ihstate, ihcol⟩
      constructor
      · have hs := hwell.1 t
        rw [ihstate, ihcol 0] at hs
        change P.state t.succ = nextControlState M (run M t.val c).l (run M t.val c).var
          (cells (run M t.val c).stk 0) at hs
        rw [cells_zero_eq_heads, nextControlState_exact] at hs
        simpa only [Fin.val_succ, run_succ'] using hs
      · intro i
        by_cases hi : i.val < H
        · let j : Fin H := ⟨i.val,hi⟩
          have hji : j.castSucc = i := Fin.ext rfl
          have hs := hwell.2.1 t j
          rw [hji, ihstate, ihcol, ihcol, ihcol] at hs
          change P.column t.succ i = nextCells (run M t.val c).l (run M t.val c).var
            (decide (i.val=0)) (cells (run M t.val c).stk (i.val-1))
            (cells (run M t.val c).stk i.val) (cells (run M t.val c).stk (i.val+1)) at hs
          rw [nextCells_exact] at hs
          simpa only [Fin.val_succ, run_succ'] using hs
        · have hiH : i = Fin.last H := Fin.ext (by have hlt := i.isLt; simp; omega)
          rw [hiH, hwell.2.2]
          symm
          apply cells_blank_of_length
          intro k
          exact (run_stack_height M t.succ.val c k).trans
            (by have ht := t.isLt; have hk := hheight k; simp only [Fin.val_succ]; omega)

theorem Tableau.eq_trajectory (P : Tableau Γ Λ σ H T) (M : Λ → TM2.Stmt Γ Λ σ)
    (c : Cfg Γ Λ σ) (hheight : ∀ k, (c.stk k).length + T ≤ H)
    (hinit : P.Initial c) (hwell : P.WellFormed M) : P = trajectory M c H T := by
  have h := P.encodes_run M c hheight hinit hwell
  cases P with
  | mk state column =>
      congr
      · funext t
        exact (h t).1
      · funext t i
        exact (h t).2 i

end ImpDichotomy.Complexity.TM2Micro

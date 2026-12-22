import ImpDichotomy.Complexity.MachineMicroControl

/-!
# Local rules for the primitive verifier tableau

The next control/state reads only the old control/state and stack heads.
At a fixed column, new cells read only the old control/state and neighboring
columns. Both are fixed finite-arity rules once the verifier is fixed.
-/

namespace ImpDichotomy.Complexity.TM2Micro

open Turing

section Rules

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def heads (S : ∀ k, List (Γ k)) : ∀ k, Option (Γ k) := fun k => (S k).head?

def representative (pc : Option (TM2.Stmt Γ Λ σ)) (v : σ) (h : ∀ k, Option (Γ k)) : Cfg Γ Λ σ :=
  ⟨pc,v,fun k => (h k).toList⟩

theorem step_control_state_congr (M : Λ → TM2.Stmt Γ Λ σ) (a b : Cfg Γ Λ σ)
    (hpc : a.l = b.l) (hv : a.var = b.var) (hh : heads a.stk = heads b.stk) :
    (step M a).l = (step M b).l ∧ (step M a).var = (step M b).var := by
  rcases a with ⟨pc,v,S⟩
  rcases b with ⟨pc',v',T⟩
  change pc = pc' at hpc
  change v = v' at hv
  subst pc'
  subst v'
  have hheads (k : K) : (S k).head? = (T k).head? := congrFun hh k
  cases pc with
  | none => exact ⟨rfl,rfl⟩
  | some q => cases q <;> simp only [step, hheads, and_self, true_and]

def nextControlState (M : Λ → TM2.Stmt Γ Λ σ) (pc : Option (TM2.Stmt Γ Λ σ))
    (v : σ) (h : ∀ k, Option (Γ k)) : Option (TM2.Stmt Γ Λ σ) × σ :=
  let c := step M (representative pc v h)
  (c.l,c.var)

theorem nextControlState_exact (M : Λ → TM2.Stmt Γ Λ σ) (c : Cfg Γ Λ σ) :
    nextControlState M c.l c.var (heads c.stk) = ((step M c).l,(step M c).var) := by
  apply Prod.ext
  · exact (step_control_state_congr M (representative c.l c.var (heads c.stk)) c rfl rfl
      (by funext k; simp [heads,representative])).1
  · exact (step_control_state_congr M (representative c.l c.var (heads c.stk)) c rfl rfl
      (by funext k; simp [heads,representative])).2

def cells (S : ∀ k, List (Γ k)) (i : ℕ) : ∀ k, Option (Γ k) := fun k => (S k)[i]?

def nextCells (pc : Option (TM2.Stmt Γ Λ σ)) (v : σ) (first : Bool)
    (left current right : ∀ k, Option (Γ k)) : ∀ k, Option (Γ k) :=
  match pc with
  | some (.push k f _) => Function.update current k (if first then some (f v) else left k)
  | some (.pop k _ _) => Function.update current k (right k)
  | _ => current

theorem cells_zero_eq_heads (S : ∀ k, List (Γ k)) : cells S 0 = heads S := by
  funext k
  change (S k)[0]? = (S k).head?
  cases S k <;> rfl

theorem nextCells_exact (M : Λ → TM2.Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (i : ℕ) :
    nextCells c.l c.var (decide (i = 0)) (cells c.stk (i-1)) (cells c.stk i) (cells c.stk (i+1)) =
      cells (step M c).stk i := by
  rcases c with ⟨pc,v,S⟩
  cases pc with
  | none => rfl
  | some q =>
    cases q with
    | push j f q =>
        funext k
        by_cases hk : k = j
        · subst k
          simp only [step, nextCells, cells, Function.update_self]
          cases i with
          | zero => rfl
          | succ i => simp
        · simp only [step, nextCells, cells, Function.update_of_ne hk]
    | pop j f q =>
        funext k
        by_cases hk : k = j
        · subst k
          simp only [step, nextCells, cells, Function.update_self]
          exact List.getElem?_tail.symm
        · simp only [step, nextCells, cells, Function.update_of_ne hk]
    | peek j f q | load f q | branch f q r | goto f | halt => rfl

theorem step_stack_length (M : Λ → TM2.Stmt Γ Λ σ) (c : Cfg Γ Λ σ) (k : K) :
    ((step M c).stk k).length ≤ (c.stk k).length + 1 := by
  rcases c with ⟨pc,v,S⟩
  cases pc with
  | none => simp [step]
  | some q =>
    cases q with
    | push j f q =>
        by_cases hk : k = j
        · subst k; simp [step]
        · simp only [step, Function.update_of_ne hk]; omega
    | pop j f q =>
        by_cases hk : k = j
        · subst k; simp [step]; omega
        · simp only [step, Function.update_of_ne hk]; omega
    | peek j f q | load f q | branch f q r | goto f | halt => simp [step]

theorem run_stack_height (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : Cfg Γ Λ σ) (k : K) :
    ((run M n c).stk k).length ≤ (c.stk k).length + n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
      have h := step_stack_length M (run M n c) k
      rw [run, Function.iterate_succ_apply']
      exact h.trans (by omega)

end Rules

end ImpDichotomy.Complexity.TM2Micro

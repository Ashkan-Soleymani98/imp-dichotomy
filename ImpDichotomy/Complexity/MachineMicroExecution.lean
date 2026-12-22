import ImpDichotomy.Complexity.MachinePaddedSimulation

/-!
# Literal primitive execution of finite TM2 statements

One primitive transition executes exactly one push, peek, pop, load,
branch, jump or halt. A macro statement executes in at most its fixed
syntax depth. This is a semantic normal form for the Boolean tableau,
with its overhead derived from the actual source program.
-/

namespace ImpDichotomy.Complexity.TM2Micro

open Turing

section Statements

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

abbrev Cfg (Γ : K → Type) (Λ σ : Type) := TM2.Cfg Γ (TM2.Stmt Γ Λ σ) σ

def embed (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : Cfg Γ Λ σ :=
  ⟨c.l.map M, c.var, c.stk⟩

def step (M : Λ → TM2.Stmt Γ Λ σ) : Cfg Γ Λ σ → Cfg Γ Λ σ
  | ⟨none, v, S⟩ => ⟨none, v, S⟩
  | ⟨some (.push k f q), v, S⟩ => ⟨some q, v, Function.update S k (f v :: S k)⟩
  | ⟨some (.peek k f q), v, S⟩ => ⟨some q, f v (S k).head?, S⟩
  | ⟨some (.pop k f q), v, S⟩ => ⟨some q, f v (S k).head?, Function.update S k (S k).tail⟩
  | ⟨some (.load f q), v, S⟩ => ⟨some q, f v, S⟩
  | ⟨some (.branch f q r), v, S⟩ => ⟨some (if f v then q else r), v, S⟩
  | ⟨some (.goto f), v, S⟩ => ⟨some (M (f v)), v, S⟩
  | ⟨some .halt, v, S⟩ => ⟨none, v, S⟩

def run (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : Cfg Γ Λ σ) : Cfg Γ Λ σ :=
  (step M)^[n] c

theorem run_succ (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : Cfg Γ Λ σ) :
    run M (n+1) c = run M n (step M c) :=
  Function.iterate_succ_apply _ _ _

theorem run_succ' (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : Cfg Γ Λ σ) :
    run M (n+1) c = step M (run M n c) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add (M : Λ → TM2.Stmt Γ Λ σ) (a b : ℕ) (c : Cfg Γ Λ σ) :
    run M (a+b) c = run M a (run M b c) :=
  Function.iterate_add_apply _ _ _ _

def cost : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => cost q + 1
  | .branch _ q r => max (cost q) (cost r) + 1
  | .goto _ | .halt => 1

theorem cost_pos (q : TM2.Stmt Γ Λ σ) : 0 < cost q := by
  cases q <;> simp [cost]

theorem execute_statement (M : Λ → TM2.Stmt Γ Λ σ) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    ∃ n, 0 < n ∧ n ≤ cost q ∧ run M n ⟨some q,v,S⟩ = embed M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    obtain ⟨n, hn, hcost, hrun⟩ := ih v (Function.update S k (f v :: S k))
    exact ⟨n+1, by omega, Nat.add_le_add_right hcost 1, (run_succ M n _).trans hrun⟩
  | peek k f q ih =>
    obtain ⟨n, hn, hcost, hrun⟩ := ih (f v (S k).head?) S
    exact ⟨n+1, by omega, Nat.add_le_add_right hcost 1, (run_succ M n _).trans hrun⟩
  | pop k f q ih =>
    obtain ⟨n, hn, hcost, hrun⟩ := ih (f v (S k).head?) (Function.update S k (S k).tail)
    exact ⟨n+1, by omega, Nat.add_le_add_right hcost 1, (run_succ M n _).trans hrun⟩
  | load f q ih =>
    obtain ⟨n, hn, hcost, hrun⟩ := ih (f v) S
    exact ⟨n+1, by omega, Nat.add_le_add_right hcost 1, (run_succ M n _).trans hrun⟩
  | branch f q r ihq ihr =>
    cases hf : f v
    · obtain ⟨n, hn, hcost, hrun⟩ := ihr v S
      refine ⟨n+1, by omega, ?_, ?_⟩
      · exact Nat.add_le_add_right (hcost.trans (Nat.le_max_right _ _)) 1
      · simpa only [run_succ, step, hf, Bool.false_eq_true, if_false, TM2.stepAux, cond_false] using hrun
    · obtain ⟨n, hn, hcost, hrun⟩ := ihq v S
      refine ⟨n+1, by omega, ?_, ?_⟩
      · exact Nat.add_le_add_right (hcost.trans (Nat.le_max_left _ _)) 1
      · simpa only [run_succ, step, hf, if_true, TM2.stepAux, cond_true] using hrun
  | goto f => exact ⟨1, by omega, le_rfl, rfl⟩
  | halt => exact ⟨1, by omega, le_rfl, rfl⟩

theorem run_halt (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (v : σ) (S : ∀ k, List (Γ k)) :
    run M n ⟨none,v,S⟩ = ⟨none,v,S⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (run_succ M n _).trans ih

theorem run_of_halted (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : Cfg Γ Λ σ) (hc : c.l = none) :
    run M n c = c := by
  rcases c with ⟨label,v,S⟩
  change label = none at hc
  subst label
  exact run_halt M n v S

end Statements

def overhead (tm : FinTM2) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup (fun l : tm.Λ => cost (tm.m l))

theorem cost_le_overhead (tm : FinTM2) (l : tm.Λ) : cost (tm.m l) ≤ overhead tm := by
  letI := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => cost (tm.m l)) (Finset.mem_univ l)

theorem simulate_step (tm : FinTM2) {a b : tm.Cfg} (h : tm.step a = some b) :
    ∃ n, n ≤ overhead tm ∧ run tm.m n (embed tm.m a) = embed tm.m b := by
  rcases a with ⟨label,v,S⟩
  cases label with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    obtain ⟨n, _, hn, hrun⟩ := execute_statement tm.m (tm.m l) v S
    refine ⟨n, hn.trans (cost_le_overhead tm l), ?_⟩
    have hb : TM2.stepAux (tm.m l) v S = b := Option.some.inj h
    exact hrun.trans (congrArg (embed tm.m) hb)

theorem simulate_bind (tm : FinTM2) (n : ℕ) (a b : tm.Cfg)
    (h : ((fun c : Option tm.Cfg => c.bind tm.step)^[n]) (some a) = some b) :
    ∃ s, s ≤ n * overhead tm ∧ run tm.m s (embed tm.m a) = embed tm.m b := by
  induction n generalizing a with
  | zero =>
      have hab : a = b := Option.some.inj h
      exact ⟨0, Nat.zero_le _, congrArg (embed tm.m) hab⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h
      cases ha : tm.step a with
      | none =>
          simp only [Option.bind_some, ha, FiniteReachableAlphabet.bind_iterate_none] at h
          exact False.elim (Option.noConfusion h)
      | some a' =>
          have hn : ((fun c : Option tm.Cfg => c.bind tm.step)^[n]) (some a') = some b := by
            simpa only [Option.bind_some, ha] using h
          obtain ⟨s, hs, hsim⟩ := ih a' hn
          obtain ⟨t, ht, hstep⟩ := simulate_step tm ha
          refine ⟨s+t, ?_, ?_⟩
          · simpa only [Nat.succ_mul] using Nat.add_le_add hs ht
          · rw [run_add, hstep, hsim]

theorem simulate_evals (tm : FinTM2) {a b : tm.Cfg} (h : EvalsTo tm.step a (some b)) :
    ∃ s, s ≤ h.steps * overhead tm ∧ run tm.m s (embed tm.m a) = embed tm.m b :=
  simulate_bind tm h.steps a b h.evals_in_steps

theorem simulate_time (tm : FinTM2) {a b : tm.Cfg} {bound : ℕ}
    (h : EvalsToInTime tm.step a (some b) bound) (hb : b.l = none) :
    run tm.m (bound * overhead tm) (embed tm.m a) = embed tm.m b := by
  obtain ⟨s, hs, hsim⟩ := simulate_evals tm h.toEvalsTo
  have hs' : s ≤ bound * overhead tm := hs.trans (Nat.mul_le_mul_right _ h.steps_le_m)
  have heq : bound * overhead tm = (bound * overhead tm - s) + s := (Nat.sub_add_cancel hs').symm
  rw [heq, run_add, hsim]
  exact run_of_halted tm.m _ (embed tm.m b) (by simp only [embed, hb, Option.map_none])

theorem outputsInTime_micro_run (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (bound : ℕ) (h : TM2OutputsInTime tm input (some output) bound) :
    run tm.m (bound * overhead tm) (embed tm.m (initList tm input)) = embed tm.m (haltList tm output) :=
  simulate_time tm h rfl

end ImpDichotomy.Complexity.TM2Micro

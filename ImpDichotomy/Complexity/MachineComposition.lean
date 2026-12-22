import ImpDichotomy.Complexity.Machine

/-!
# Checked foundations for composing actual TM2 machines

The simulation lemmas preserve the exact number of TM2 steps and permit a
source halt to jump to a continuation. The stack-growth lemmas count pushes
in the finite source program. No use is made of Mathlib's unfinished general
polynomial-time composition declaration.
-/

namespace ImpDichotomy.Complexity.MachineComposition

open Turing

@[simp]
theorem iterate_bind_none {S : Type} (f : S → Option S) (n : ℕ) :
    (flip bind f)^[n] (none : Option S) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply, flip] using ih

/-- Only successful source transitions need to commute. Thus a source halted
configuration may be sent to an active continuation in the target machine. -/
theorem simulate_run {S T : Type} (f : S → Option S) (g : T → Option T)
    (lift : S → T)
    (hstep : ∀ a b, f a = some b → g (lift a) = some (lift b))
    (n : ℕ) (a b : S)
    (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (lift a)) = some (lift b) := by
  induction n generalizing a with
  | zero =>
    have hab : a = b := Option.some.inj h
    simp [hab]
  | succ n ih =>
    cases hs : f a with
    | none =>
      have hh : (flip bind f)^[n] none = some b := by
        simpa [Function.iterate_succ_apply, flip, hs] using h
      have hbad : (none : Option S) = some b := (iterate_bind_none f n).symm.trans hh
      contradiction
    | some c =>
      have htail : (flip bind f)^[n] (some c) = some b := by
        simpa [Function.iterate_succ_apply, flip, hs] using h
      simpa [Function.iterate_succ_apply, flip, hstep a c hs] using ih c htail

def simulate_evalsTo {S T : Type} (f : S → Option S) (g : T → Option T)
    (lift : S → T)
    (hstep : ∀ a b, f a = some b → g (lift a) = some (lift b))
    (a b : S) (h : EvalsTo f a (some b)) : EvalsTo g (lift a) (some (lift b)) where
  steps := h.steps
  evals_in_steps := simulate_run f g lift hstep h.steps a b h.evals_in_steps

def simulate_evalsToInTime {S T : Type} (f : S → Option S) (g : T → Option T)
    (lift : S → T)
    (hstep : ∀ a b, f a = some b → g (lift a) = some (lift b))
    (a b : S) (m : ℕ) (h : EvalsToInTime f a (some b) m) :
    EvalsToInTime g (lift a) (some (lift b)) m where
  toEvalsTo := simulate_evalsTo f g lift hstep a b h.toEvalsTo
  steps_le_m := h.steps_le_m

/-- A finite run whose successful transitions increase a weight by at most `c`
increases that weight by at most `steps*c`. -/
theorem run_weight_bound {S : Type} (f : S → Option S) (weight : S → ℕ) (c : ℕ)
    (hstep : ∀ a b, f a = some b → weight b ≤ weight a + c)
    (n : ℕ) (a b : S) (h : (flip bind f)^[n] (some a) = some b) :
    weight b ≤ weight a + n * c := by
  induction n generalizing a with
  | zero =>
    have hab : a = b := Option.some.inj h
    simp [hab]
  | succ n ih =>
    cases hs : f a with
    | none =>
      have hh : (flip bind f)^[n] none = some b := by
        simpa [Function.iterate_succ_apply, flip, hs] using h
      have hbad : (none : Option S) = some b := (iterate_bind_none f n).symm.trans hh
      contradiction
    | some d =>
      have htail : (flip bind f)^[n] (some d) = some b := by
        simpa [Function.iterate_succ_apply, flip, hs] using h
      have hi := ih d htail
      have hd := hstep a d hs
      calc
        weight b ≤ weight d + n * c := hi
        _ ≤ (weight a + c) + n * c := Nat.add_le_add_right hd _
        _ = weight a + (n + 1) * c := by simp only [Nat.add_mul, Nat.one_mul]; omega

namespace TM2

variable {K : Type} {Γ : K → Type} {Λ Λ' σ : Type} [DecidableEq K]

def mapLabel (label : Λ → Λ') (halt : Option Λ') : Option Λ → Option Λ'
  | none => halt
  | some l => some (label l)

def liftCfg (label : Λ → Λ') (halt : Option Λ') (c : Turing.TM2.Cfg Γ Λ σ) :
    Turing.TM2.Cfg Γ Λ' σ := ⟨mapLabel label halt c.l, c.var, c.stk⟩

/-- Translate jumps and optionally replace `halt` with a jump to a continuation. -/
def translate (label : Λ → Λ') (halt : Option Λ') :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ' σ
  | .push k f q => .push k f (translate label halt q)
  | .peek k f q => .peek k f (translate label halt q)
  | .pop k f q => .pop k f (translate label halt q)
  | .load f q => .load f (translate label halt q)
  | .branch f q r => .branch f (translate label halt q) (translate label halt r)
  | .goto f => .goto (label ∘ f)
  | .halt => match halt with
    | none => .halt
    | some l => .goto (fun _ => l)

theorem translate_stepAux (label : Λ → Λ') (halt : Option Λ')
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (stk : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (translate label halt q) v stk =
      liftCfg label halt (Turing.TM2.stepAux q v stk) := by
  induction q generalizing v stk with
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih =>
    simpa [translate, Turing.TM2.stepAux] using ih _ _
  | branch f q r ihq ihr =>
    cases hf : f v <;> simp [translate, Turing.TM2.stepAux, hf, ihq, ihr]
  | goto f => rfl
  | halt => cases halt <;> rfl

theorem translate_step (label : Λ → Λ') (halt : Option Λ')
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (N : Λ' → Turing.TM2.Stmt Γ Λ' σ)
    (hN : ∀ l, N (label l) = translate label halt (M l))
    (a b : Turing.TM2.Cfg Γ Λ σ) (h : Turing.TM2.step M a = some b) :
    Turing.TM2.step N (liftCfg label halt a) = some (liftCfg label halt b) := by
  rcases a with ⟨al, v, stk⟩
  cases al with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    have hb : Turing.TM2.stepAux (M l) v stk = b := Option.some.inj h
    rw [← hb]
    change some (Turing.TM2.stepAux (N (label l)) v stk) = _
    rw [hN, translate_stepAux]

/-- Maximum number of pushes along any branch of one finite statement. -/
def pushes : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

theorem stepAux_stack_length (q : Turing.TM2.Stmt Γ Λ σ) (v : σ)
    (stk : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v stk).stk k).length ≤ (stk k).length + pushes q := by
  induction q generalizing v stk with
  | push j f q ih =>
    have hi := ih v (Function.update stk j (f v :: stk j))
    have hu : ((Function.update stk j (f v :: stk j)) k).length ≤ (stk k).length + 1 := by
      by_cases hj : k = j
      · subst k; simp
      · simp [Function.update_of_ne hj]
    change ((Turing.TM2.stepAux q v (Function.update stk j (f v :: stk j))).stk k).length ≤ _
    have hi' := hi
    simp only [pushes]
    omega
  | peek j f q ih => simpa [pushes, Turing.TM2.stepAux] using ih (f v (stk j).head?) stk
  | pop j f q ih =>
    have hi := ih (f v (stk j).head?) (Function.update stk j (stk j).tail)
    have hu : ((Function.update stk j (stk j).tail) k).length ≤ (stk k).length := by
      by_cases hj : k = j
      · subst k; simp
      · simp [Function.update_of_ne hj]
    change ((Turing.TM2.stepAux q (f v (stk j).head?)
      (Function.update stk j (stk j).tail)).stk k).length ≤ _
    simp only [pushes]
    omega
  | load f q ih => simpa [pushes, Turing.TM2.stepAux] using ih (f v) stk
  | branch f q r ihq ihr =>
    cases hf : f v
    · simpa [Turing.TM2.stepAux, hf, pushes] using (ihr v stk).trans
        (Nat.add_le_add_left (Nat.le_max_right (pushes q) (pushes r)) (stk k).length)
    · simpa [Turing.TM2.stepAux, hf, pushes] using (ihq v stk).trans
        (Nat.add_le_add_left (Nat.le_max_left (pushes q) (pushes r)) (stk k).length)
  | goto f => simp [Turing.TM2.stepAux, pushes]
  | halt => simp [Turing.TM2.stepAux, pushes]

end TM2

/-- A uniform finite-program bound on pushes made by one machine step. -/
def pushBound (tm : FinTM2) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup (fun l => TM2.pushes (tm.m l))

theorem machine_step_stack_length (tm : FinTM2) (a b : tm.Cfg)
    (h : tm.step a = some b) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + pushBound tm := by
  letI := tm.ΛFin
  rcases a with ⟨al, v, stk⟩
  cases al with
  | none => simp [FinTM2.step, Turing.TM2.step] at h
  | some l =>
    have hb : Turing.TM2.stepAux (tm.m l) v stk = b := Option.some.inj h
    rw [← hb]
    exact (TM2.stepAux_stack_length (tm.m l) v stk k).trans
      (Nat.add_le_add_left
        (show TM2.pushes (tm.m l) ≤ pushBound tm from
          by
            unfold pushBound
            exact Finset.le_sup (f := fun l : tm.Λ => TM2.pushes (tm.m l))
              (Finset.mem_univ l)) _)

theorem machine_run_stack_length (tm : FinTM2) (a b : tm.Cfg)
    (h : EvalsTo tm.step a (some b)) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + h.steps * pushBound tm :=
  run_weight_bound tm.step (fun c => (c.stk k).length) (pushBound tm)
    (fun a b hs => machine_step_stack_length tm a b hs k)
    h.steps a b h.evals_in_steps

/-- A machine cannot hide a superpolynomial output in one finite statement:
output length is at most input length plus the step bound times a program constant. -/
theorem outputsInTime_length (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime tm input (some output) m) :
    output.length ≤ input.length + m * pushBound tm := by
  have hg := machine_run_stack_length tm (initList tm input) (haltList tm output)
    h.toEvalsTo tm.k₁
  have hinit_all (k : tm.K) : ((initList tm input).stk k).length ≤ input.length := by
    by_cases hk : k = tm.k₀
    · subst k; simp [initList]
    · simp [initList, hk]
  have hhalt : ((haltList tm output).stk tm.k₁).length = output.length := by
    simp [haltList]
  rw [hhalt] at hg
  exact hg.trans (Nat.add_le_add (hinit_all tm.k₁) (Nat.mul_le_mul_right _ h.steps_le_m))

end ImpDichotomy.Complexity.MachineComposition

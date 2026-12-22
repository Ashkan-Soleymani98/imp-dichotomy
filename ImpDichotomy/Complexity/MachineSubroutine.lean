import ImpDichotomy.Complexity.MachineStackFrame

/-!
# Framed subroutines with an arbitrary target label space

Several subroutines may share their stack region while using disjoint label
images. Every source instruction is translated explicitly, including halting
to the specified continuation. Frame stacks and step counts are preserved.
-/

namespace ImpDichotomy.Complexity.MachineComposition.Subroutine

open Turing

variable {K J : Type} {Γ : K → Type} {Δ : J → Type} {Λ Ω σ : Type}
variable [DecidableEq K] [DecidableEq J]

def liftCfg (label : Λ → Ω) (continuation : Ω) (frame : ∀ j, List (Δ j))
    (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (StackFrame.alphabet Γ Δ) Ω σ :=
  ⟨MachineComposition.TM2.mapLabel label (some continuation) c.l,
    c.var, StackFrame.joinStacks c.stk frame⟩

def compile (label : Λ → Ω) (continuation : Ω) :
    TM2.Stmt Γ Λ σ → TM2.Stmt (StackFrame.alphabet Γ Δ) Ω σ
  | .push k f q => .push (.inl k) f (compile label continuation q)
  | .peek k f q => .peek (.inl k) f (compile label continuation q)
  | .pop k f q => .pop (.inl k) f (compile label continuation q)
  | .load f q => .load f (compile label continuation q)
  | .branch f q r => .branch f (compile label continuation q) (compile label continuation r)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => continuation)

theorem compile_stepAux (label : Λ → Ω) (continuation : Ω) (q : TM2.Stmt Γ Λ σ)
    (state : σ) (source : ∀ k, List (Γ k)) (frame : ∀ j, List (Δ j)) :
    TM2.stepAux (compile label continuation q) state (StackFrame.joinStacks source frame) =
      liftCfg label continuation frame (TM2.stepAux q state source) := by
  induction q generalizing state source with
  | push k f q ih =>
    simp only [compile, TM2.stepAux]
    rw [← StackFrame.stacks_update_left]
    exact ih state (Function.update source k (f state :: source k))
  | peek k f q ih =>
    simpa only [compile, TM2.stepAux, StackFrame.joinStacks] using
      ih (f state (source k).head?) source
  | pop k f q ih =>
    simp only [compile, TM2.stepAux, StackFrame.joinStacks]
    rw [← StackFrame.stacks_update_left]
    exact ih (f state (source k).head?) (Function.update source k (source k).tail)
  | load f q ih => simpa only [compile, TM2.stepAux] using ih (f state) source
  | branch f q r ihq ihr =>
    cases hf : f state <;> simp [compile, TM2.stepAux, hf, ihq, ihr]
  | goto f => rfl
  | halt => rfl

theorem compile_step (label : Λ → Ω) (continuation : Ω)
    (M : Λ → TM2.Stmt Γ Λ σ) (N : Ω → TM2.Stmt (StackFrame.alphabet Γ Δ) Ω σ)
    (hN : ∀ l, N (label l) = compile label continuation (M l))
    (frame : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ Λ σ) (h : TM2.step M a = some b) :
    TM2.step N (liftCfg label continuation frame a) = some (liftCfg label continuation frame b) := by
  rcases a with ⟨al, state, source⟩
  cases al with
  | none => simp [TM2.step] at h
  | some al =>
    have hb : TM2.stepAux (M al) state source = b := Option.some.inj h
    rw [← hb]
    change some (TM2.stepAux (N (label al)) state (StackFrame.joinStacks source frame)) = _
    rw [hN, compile_stepAux]

def run (label : Λ → Ω) (continuation : Ω)
    (M : Λ → TM2.Stmt Γ Λ σ) (N : Ω → TM2.Stmt (StackFrame.alphabet Γ Δ) Ω σ)
    (hN : ∀ l, N (label l) = compile label continuation (M l))
    (frame : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ Λ σ) (m : ℕ)
    (h : EvalsToInTime (TM2.step M) a (some b) m) :
    EvalsToInTime (TM2.step N) (liftCfg label continuation frame a)
      (some (liftCfg label continuation frame b)) m :=
  simulate_evalsToInTime (TM2.step M) (TM2.step N) (liftCfg label continuation frame)
    (fun a b hs => compile_step label continuation M N hN frame a b hs) a b m h

end ImpDichotomy.Complexity.MachineComposition.Subroutine

import ImpDichotomy.Complexity.MachineComposition

/-!
# TM2 subroutines preserving extra stacks

Source stacks occupy the left summand of a larger finite stack index space.
The right-hand frame is preserved exactly. Source halting jumps to a fixed
continuation label. The simulation preserves the exact TM2 step count.
-/

namespace ImpDichotomy.Complexity.MachineComposition.StackFrame

open Turing

variable {K J : Type} {Γ : K → Type} {Δ : J → Type} {Λ Ω σ : Type}
variable [DecidableEq K] [DecidableEq J]

def alphabet (Γ : K → Type) (Δ : J → Type) : K ⊕ J → Type
  | .inl k => Γ k
  | .inr j => Δ j

def joinStacks (source : ∀ k, List (Γ k)) (frame : ∀ j, List (Δ j)) :
    ∀ k, List (alphabet Γ Δ k)
  | .inl k => source k
  | .inr j => frame j

theorem stacks_update_left (source : ∀ k, List (Γ k)) (frame : ∀ j, List (Δ j))
    (k : K) (word : List (Γ k)) :
    joinStacks (Function.update source k word) frame =
      Function.update (joinStacks source frame) (.inl k) word := by
  funext index
  cases index with
  | inl i =>
    by_cases hi : i = k
    · subst i; simp [joinStacks]
    · have hne : (Sum.inl i : K ⊕ J) ≠ .inl k := fun h => hi (Sum.inl.inj h)
      rw [Function.update_of_ne hne]
      simp [joinStacks, Function.update_of_ne hi]
  | inr j => simp [joinStacks]

def liftCfg (frame : ∀ j, List (Δ j)) (continuation : Ω) (c : TM2.Cfg Γ Λ σ) :
    TM2.Cfg (alphabet Γ Δ) (Λ ⊕ Ω) σ :=
  ⟨MachineComposition.TM2.mapLabel Sum.inl (some (.inr continuation)) c.l,
    c.var, joinStacks c.stk frame⟩

def compile (continuation : Ω) : TM2.Stmt Γ Λ σ → TM2.Stmt (alphabet Γ Δ) (Λ ⊕ Ω) σ
  | .push k f q => .push (.inl k) f (compile continuation q)
  | .peek k f q => .peek (.inl k) f (compile continuation q)
  | .pop k f q => .pop (.inl k) f (compile continuation q)
  | .load f q => .load f (compile continuation q)
  | .branch f q r => .branch f (compile continuation q) (compile continuation r)
  | .goto f => .goto (Sum.inl ∘ f)
  | .halt => .goto (fun _ => .inr continuation)

theorem compile_stepAux (continuation : Ω) (q : TM2.Stmt Γ Λ σ) (state : σ)
    (source : ∀ k, List (Γ k)) (frame : ∀ j, List (Δ j)) :
    TM2.stepAux (compile continuation q) state (joinStacks source frame) =
      liftCfg frame continuation (TM2.stepAux q state source) := by
  induction q generalizing state source with
  | push k f q ih =>
    simp only [compile, TM2.stepAux]
    rw [← stacks_update_left]
    exact ih state (Function.update source k (f state :: source k))
  | peek k f q ih =>
    simpa only [compile, TM2.stepAux, joinStacks] using ih (f state (source k).head?) source
  | pop k f q ih =>
    simp only [compile, TM2.stepAux, joinStacks]
    rw [← stacks_update_left]
    exact ih (f state (source k).head?) (Function.update source k (source k).tail)
  | load f q ih => simpa only [compile, TM2.stepAux] using ih (f state) source
  | branch f q r ihq ihr =>
    cases hf : f state <;> simp [compile, TM2.stepAux, hf, ihq, ihr]
  | goto f => rfl
  | halt => rfl

theorem compile_step (continuation : Ω) (M : Λ → TM2.Stmt Γ Λ σ)
    (N : Λ ⊕ Ω → TM2.Stmt (alphabet Γ Δ) (Λ ⊕ Ω) σ)
    (hN : ∀ l, N (.inl l) = compile continuation (M l))
    (frame : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ Λ σ) (h : TM2.step M a = some b) :
    TM2.step N (liftCfg frame continuation a) = some (liftCfg frame continuation b) := by
  rcases a with ⟨label, state, source⟩
  cases label with
  | none => simp [TM2.step] at h
  | some label =>
    have hb : TM2.stepAux (M label) state source = b := Option.some.inj h
    rw [← hb]
    change some (TM2.stepAux (N (.inl label)) state (joinStacks source frame)) = _
    rw [hN, compile_stepAux]

def run (continuation : Ω) (M : Λ → TM2.Stmt Γ Λ σ)
    (N : Λ ⊕ Ω → TM2.Stmt (alphabet Γ Δ) (Λ ⊕ Ω) σ)
    (hN : ∀ l, N (.inl l) = compile continuation (M l))
    (frame : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ Λ σ) (m : ℕ)
    (h : EvalsToInTime (TM2.step M) a (some b) m) :
    EvalsToInTime (TM2.step N) (liftCfg frame continuation a)
      (some (liftCfg frame continuation b)) m :=
  simulate_evalsToInTime (TM2.step M) (TM2.step N) (liftCfg frame continuation)
    (fun a b hs => compile_step continuation M N hN frame a b hs) a b m h

end ImpDichotomy.Complexity.MachineComposition.StackFrame

import ImpDichotomy.Complexity.MachineEmbedding

/-!
# Embedded subroutines preserving arbitrary disjoint stacks

This combines injective stack embeddings, finite state retractions and label
translation. Stack positions outside the source image retain an arbitrary
frame throughout the exact-step simulation.
-/

namespace ImpDichotomy.Complexity.MachineComposition.FramedEmbedding

open Turing MachineEmbedding

variable {K J : Type} {Γ : K → Type} {Δ : J → Type}
variable {σ τ Λ Ω : Type}

noncomputable def fill (E : Stacks Γ Δ) (source : ∀ k, List (Γ k))
    (frame : ∀ j, List (Δ j)) (j : J) : List (Δ j) := by
  classical
  exact E.lift source j ++ if ∃ k, E.index k = j then [] else frame j

theorem fill_index (E : Stacks Γ Δ) (source : ∀ k, List (Γ k))
    (frame : ∀ j, List (Δ j)) (k : K) :
    fill E source frame (E.index k) = (source k).map (E.symbol k) := by
  classical
  simp [fill, Stacks.lift_index, show ∃ i, E.index i = E.index k from ⟨k, rfl⟩]

theorem fill_outside (E : Stacks Γ Δ) (source : ∀ k, List (Γ k))
    (frame : ∀ j, List (Δ j)) (j : J) (hj : ¬ ∃ k, E.index k = j) :
    fill E source frame j = frame j := by
  classical
  simp [fill, Stacks.lift, hj]

variable [DecidableEq K] [DecidableEq J]

theorem fill_update (E : Stacks Γ Δ) (source : ∀ k, List (Γ k))
    (frame : ∀ j, List (Δ j)) (k : K) (word : List (Γ k)) :
    fill E (Function.update source k word) frame =
      Function.update (fill E source frame) (E.index k) (word.map (E.symbol k)) := by
  classical
  funext j
  by_cases hj : j = E.index k
  · subst j
    simp [fill_index]
  · rw [Function.update_of_ne hj]
    simp only [fill, Stacks.lift_update, Function.update_of_ne hj]

noncomputable def embedCfg (E : Stacks Γ Δ) (V : State σ τ)
    (frame : ∀ j, List (Δ j)) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Δ Λ τ :=
  ⟨c.l, V.embed c.var, fill E c.stk frame⟩

theorem embed_stepAux (E : Stacks Γ Δ) (V : State σ τ) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (source : ∀ k, List (Γ k)) (frame : ∀ j, List (Δ j)) :
    TM2.stepAux (MachineEmbedding.compile E V q) (V.embed v) (fill E source frame) =
      embedCfg E V frame (TM2.stepAux q v source) := by
  induction q generalizing v source with
  | push k f q ih =>
    simp only [MachineEmbedding.compile, TM2.stepAux, V.project_embed, fill_index]
    rw [← List.map_cons, ← fill_update]
    exact ih v (Function.update source k (f v :: source k))
  | peek k f q ih =>
    simpa only [MachineEmbedding.compile, TM2.stepAux, V.project_embed, fill_index,
      MachineEmbedding.symbol_head] using ih (f v (source k).head?) source
  | pop k f q ih =>
    simp only [MachineEmbedding.compile, TM2.stepAux, V.project_embed, fill_index,
      MachineEmbedding.symbol_head]
    rw [← List.map_tail, ← fill_update]
    exact ih (f v (source k).head?) (Function.update source k (source k).tail)
  | load f q ih => simpa only [MachineEmbedding.compile, TM2.stepAux, V.project_embed] using ih (f v) source
  | branch f q r ihq ihr =>
    cases hf : f v <;> simp [MachineEmbedding.compile, TM2.stepAux, V.project_embed, hf, ihq, ihr]
  | goto f => simp [MachineEmbedding.compile, TM2.stepAux, embedCfg, V.project_embed]
  | halt => rfl

noncomputable def liftCfg (E : Stacks Γ Δ) (V : State σ τ) (label : Λ → Ω) (continuation : Ω)
    (frame : ∀ j, List (Δ j)) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Δ Ω τ :=
  MachineComposition.TM2.liftCfg label (some continuation) (embedCfg E V frame c)

def compile (E : Stacks Γ Δ) (V : State σ τ) (label : Λ → Ω) (continuation : Ω)
    (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Δ Ω τ :=
  MachineComposition.TM2.translate label (some continuation) (MachineEmbedding.compile E V q)

theorem compile_stepAux (E : Stacks Γ Δ) (V : State σ τ) (label : Λ → Ω) (continuation : Ω)
    (q : TM2.Stmt Γ Λ σ) (v : σ) (source : ∀ k, List (Γ k)) (frame : ∀ j, List (Δ j)) :
    TM2.stepAux (compile E V label continuation q) (V.embed v) (fill E source frame) =
      liftCfg E V label continuation frame (TM2.stepAux q v source) := by
  rw [compile, MachineComposition.TM2.translate_stepAux, embed_stepAux]
  rfl

theorem compile_step (E : Stacks Γ Δ) (V : State σ τ) (label : Λ → Ω) (continuation : Ω)
    (M : Λ → TM2.Stmt Γ Λ σ) (N : Ω → TM2.Stmt Δ Ω τ)
    (hN : ∀ l, N (label l) = compile E V label continuation (M l))
    (frame : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ Λ σ) (h : TM2.step M a = some b) :
    TM2.step N (liftCfg E V label continuation frame a) =
      some (liftCfg E V label continuation frame b) := by
  rcases a with ⟨al, v, source⟩
  cases al with
  | none => simp [TM2.step] at h
  | some l =>
    have hb : TM2.stepAux (M l) v source = b := Option.some.inj h
    rw [← hb]
    change some (TM2.stepAux (N (label l)) (V.embed v) (fill E source frame)) = _
    rw [hN, compile_stepAux]

noncomputable def run (E : Stacks Γ Δ) (V : State σ τ) (label : Λ → Ω) (continuation : Ω)
    (M : Λ → TM2.Stmt Γ Λ σ) (N : Ω → TM2.Stmt Δ Ω τ)
    (hN : ∀ l, N (label l) = compile E V label continuation (M l))
    (frame : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ Λ σ) (m : ℕ)
    (h : EvalsToInTime (TM2.step M) a (some b) m) :
    EvalsToInTime (TM2.step N) (liftCfg E V label continuation frame a)
      (some (liftCfg E V label continuation frame b)) m :=
  simulate_evalsToInTime (TM2.step M) (TM2.step N) (liftCfg E V label continuation frame)
    (fun a b hs => compile_step E V label continuation M N hN frame a b hs) a b m h

end ImpDichotomy.Complexity.MachineComposition.FramedEmbedding

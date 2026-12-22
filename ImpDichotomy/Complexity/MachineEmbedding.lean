import ImpDichotomy.Complexity.MachineSerial

/-!
# Transporting actual TM2 programs into a larger stack and state space

Stack indices embed injectively, stack alphabets change by equivalences, and
finite internal states embed with a retraction. Statement compilation and its
step simulation preserve the exact number of machine steps.
-/

namespace ImpDichotomy.Complexity.MachineComposition

open Turing

namespace MachineEmbedding

variable {K J : Type} {Γ : K → Type} {Δ : J → Type}

structure Stacks (Γ : K → Type) (Δ : J → Type) where
  index : K → J
  injective : Function.Injective index
  symbol : ∀ k, Γ k ≃ Δ (index k)

noncomputable def Stacks.lift (E : Stacks Γ Δ) (stk : ∀ k, List (Γ k))
    (j : J) : List (Δ j) := by
  classical
  exact if h : ∃ k, E.index k = j then
    h.choose_spec ▸ (stk h.choose).map (E.symbol h.choose)
  else []

theorem Stacks.lift_index (E : Stacks Γ Δ) (stk : ∀ k, List (Γ k)) (k : K) :
    E.lift stk (E.index k) = (stk k).map (E.symbol k) := by
  classical
  unfold Stacks.lift
  split_ifs with h
  · have hk : h.choose = k := E.injective h.choose_spec
    have transport (i k : K) (hik : i = k) (hindex : E.index i = E.index k) :
        (hindex ▸ (stk i).map (E.symbol i)) = (stk k).map (E.symbol k) := by
      subst k
      rfl
    exact transport h.choose k hk h.choose_spec
  · exact False.elim (h ⟨k, rfl⟩)

theorem Stacks.lift_empty (E : Stacks Γ Δ) : E.lift (fun _ => []) = fun _ => [] := by
  classical
  funext j
  unfold Stacks.lift
  split_ifs with h
  · have transport {a b : J} (he : a = b) : (he ▸ ([] : List (Δ a))) = [] := by
      cases he
      rfl
    exact transport h.choose_spec
  · rfl

theorem Stacks.lift_update [DecidableEq K] [DecidableEq J]
    (E : Stacks Γ Δ) (stk : ∀ k, List (Γ k)) (k : K) (xs : List (Γ k)) :
    E.lift (Function.update stk k xs) =
      Function.update (E.lift stk) (E.index k) (xs.map (E.symbol k)) := by
  classical
  funext j
  by_cases hj : ∃ i, E.index i = j
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : i = k
    · subst i
      simp [E.lift_index]
    · have hindex : E.index i ≠ E.index k := fun h => hi (E.injective h)
      rw [E.lift_index, Function.update_of_ne hi, Function.update_of_ne hindex, E.lift_index]
  · have hindex : j ≠ E.index k := fun h => hj ⟨k, h.symm⟩
    rw [Function.update_of_ne hindex]
    simp [Stacks.lift, hj]

variable {σ τ Λ : Type}

structure State (σ τ : Type) where
  embed : σ → τ
  project : τ → σ
  project_embed : ∀ s, project (embed s) = s

noncomputable def liftCfg (E : Stacks Γ Δ) (V : State σ τ) (c : Turing.TM2.Cfg Γ Λ σ) :
    Turing.TM2.Cfg Δ Λ τ := ⟨c.l, V.embed c.var, E.lift c.stk⟩

def compile (E : Stacks Γ Δ) (V : State σ τ) :
    Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Δ Λ τ
  | .push k f q => .push (E.index k) (fun v => E.symbol k (f (V.project v))) (compile E V q)
  | .peek k f q => .peek (E.index k)
      (fun v x => V.embed (f (V.project v) (x.map (E.symbol k).symm))) (compile E V q)
  | .pop k f q => .pop (E.index k)
      (fun v x => V.embed (f (V.project v) (x.map (E.symbol k).symm))) (compile E V q)
  | .load f q => .load (fun v => V.embed (f (V.project v))) (compile E V q)
  | .branch f q r => .branch (fun v => f (V.project v)) (compile E V q) (compile E V r)
  | .goto f => .goto (fun v => f (V.project v))
  | .halt => .halt

theorem symbol_head (E : Stacks Γ Δ) (k : K) (xs : List (Γ k)) :
    ((xs.map (E.symbol k)).head?).map (E.symbol k).symm = xs.head? := by
  cases xs <;> simp

theorem compile_stepAux [DecidableEq K] [DecidableEq J]
    (E : Stacks Γ Δ) (V : State σ τ) (q : Turing.TM2.Stmt Γ Λ σ)
    (v : σ) (stk : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (compile E V q) (V.embed v) (E.lift stk) =
      liftCfg E V (Turing.TM2.stepAux q v stk) := by
  induction q generalizing v stk with
  | push k f q ih =>
    simp only [compile, Turing.TM2.stepAux, V.project_embed, E.lift_index]
    rw [← List.map_cons, ← E.lift_update]
    exact ih v (Function.update stk k (f v :: stk k))
  | peek k f q ih =>
    simpa only [compile, Turing.TM2.stepAux, V.project_embed, E.lift_index,
      symbol_head] using ih (f v (stk k).head?) stk
  | pop k f q ih =>
    simp only [compile, Turing.TM2.stepAux, V.project_embed, E.lift_index, symbol_head]
    rw [← List.map_tail, ← E.lift_update]
    exact ih (f v (stk k).head?) (Function.update stk k (stk k).tail)
  | load f q ih =>
    simpa only [compile, Turing.TM2.stepAux, V.project_embed] using ih (f v) stk
  | branch f q r ihq ihr =>
    cases hf : f v <;>
      simp [compile, Turing.TM2.stepAux, V.project_embed, hf, ihq, ihr]
  | goto f => simp [compile, Turing.TM2.stepAux, liftCfg, V.project_embed]
  | halt => rfl

theorem compile_step [DecidableEq K] [DecidableEq J]
    (E : Stacks Γ Δ) (V : State σ τ) (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (a b : Turing.TM2.Cfg Γ Λ σ) (h : Turing.TM2.step M a = some b) :
    Turing.TM2.step (fun l => compile E V (M l)) (liftCfg E V a) =
      some (liftCfg E V b) := by
  rcases a with ⟨al, v, stk⟩
  cases al with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    have hb : Turing.TM2.stepAux (M l) v stk = b := Option.some.inj h
    rw [← hb]
    change some (Turing.TM2.stepAux (compile E V (M l)) (V.embed v) (E.lift stk)) = _
    rw [compile_stepAux]

theorem initList_stk_update (tm : FinTM2) (input : List (tm.Γ tm.k₀)) :
    (initList tm input).stk = Function.update (fun _ => []) tm.k₀ input := by
  funext k
  by_cases hk : k = tm.k₀
  · subst k; simp [initList]
  · simp [initList, hk]

theorem haltList_stk_update (tm : FinTM2) (output : List (tm.Γ tm.k₁)) :
    (haltList tm output).stk = Function.update (fun _ => []) tm.k₁ output := by
  funext k
  by_cases hk : k = tm.k₁
  · subst k; simp [haltList]
  · simp [haltList, hk]

noncomputable def machine (tm : FinTM2) [DecidableEq J] [Fintype J] [Fintype τ]
    (E : Stacks tm.Γ Δ) (V : State tm.σ τ) : FinTM2 where
  K := J
  k₀ := E.index tm.k₀
  k₁ := E.index tm.k₁
  Γ := Δ
  Λ := tm.Λ
  ΛFin := tm.ΛFin
  main := tm.main
  σ := τ
  initialState := V.embed tm.initialState
  Γk₀Fin := @Fintype.ofEquiv _ _ tm.Γk₀Fin (E.symbol tm.k₀)
  m l := compile E V (tm.m l)

theorem cfg_ext (a b : Turing.TM2.Cfg Δ Λ τ) (hl : a.l = b.l)
    (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; cases hl; cases hv; cases hs; rfl

theorem machine_init (tm : FinTM2) [DecidableEq J] [Fintype J] [Fintype τ]
    (E : Stacks tm.Γ Δ) (V : State tm.σ τ) (input : List (tm.Γ tm.k₀)) :
    liftCfg E V (initList tm input) =
      initList (machine tm E V) (input.map (E.symbol tm.k₀)) := by
  apply cfg_ext
  · rfl
  · rfl
  · change E.lift (initList tm input).stk = _
    rw [initList_stk_update, E.lift_update, E.lift_empty, initList_stk_update]
    rfl

theorem machine_halt (tm : FinTM2) [DecidableEq J] [Fintype J] [Fintype τ]
    (E : Stacks tm.Γ Δ) (V : State tm.σ τ) (output : List (tm.Γ tm.k₁)) :
    liftCfg E V (haltList tm output) =
      haltList (machine tm E V) (output.map (E.symbol tm.k₁)) := by
  apply cfg_ext
  · rfl
  · rfl
  · change E.lift (haltList tm output).stk = _
    rw [haltList_stk_update, E.lift_update, E.lift_empty, haltList_stk_update]
    rfl

noncomputable def outputsInTime (tm : FinTM2) [DecidableEq J] [Fintype J] [Fintype τ]
    (E : Stacks tm.Γ Δ) (V : State tm.σ τ) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime tm input (some output) m) :
    TM2OutputsInTime (machine tm E V) (input.map (E.symbol tm.k₀))
      (some (output.map (E.symbol tm.k₁))) m := by
  let hlift := simulate_evalsToInTime tm.step (machine tm E V).step (liftCfg E V)
    (fun a b hs => compile_step E V tm.m a b hs)
    (initList tm input) (haltList tm output) m h
  rw [machine_init tm E V input, machine_halt tm E V output] at hlift
  exact hlift

end MachineEmbedding

end ImpDichotomy.Complexity.MachineComposition

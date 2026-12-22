import ImpDichotomy.Complexity.MachineFramedEmbedding
import ImpDichotomy.Complexity.MachineProductEncoding

/-!
# Running two machines on one copied input

The finite wrapper duplicates its binary/finite-alphabet input on disjoint
source stack regions, runs the two compiled programs sequentially, then
concatenates their tagged outputs with a separator. No source computation is
executed as a meta-level instruction.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition MachineEmbedding

namespace FanoutMachine

inductive WorkStack
  | input | temporary | joined | output
  deriving DecidableEq, Fintype

inductive WorkLabel
  | scan | duplicate | collectLeft | collectRight | reverse
  deriving DecidableEq, Fintype

abbrev Index (a b : FinTM2) := a.K ⊕ (b.K ⊕ WorkStack)
abbrev Label (a b : FinTM2) := a.Λ ⊕ (b.Λ ⊕ WorkLabel)
abbrev WorkControl (A B C : Type) := Option A × Option (ProductMachine.Symbol B C)
abbrev Control (a b : FinTM2) (A B C : Type) := a.σ × (b.σ × WorkControl A B C)

def workAlphabet (A B C : Type) : WorkStack → Type
  | .input | .temporary => A
  | .joined | .output => ProductMachine.Symbol B C

def alphabet (a b : FinTM2) (A B C : Type) : Index a b → Type
  | .inl k => a.Γ k
  | .inr (.inl k) => b.Γ k
  | .inr (.inr k) => workAlphabet A B C k

def initial (a b : FinTM2) {A B C : Type} : Control a b A B C :=
  (a.initialState, b.initialState, none, none)

def stacks₁ (a b : FinTM2) (A B C : Type) : Stacks a.Γ (alphabet a b A B C) where
  index := Sum.inl
  injective := Sum.inl_injective
  symbol _ := Equiv.refl _

def stacks₂ (a b : FinTM2) (A B C : Type) : Stacks b.Γ (alphabet a b A B C) where
  index k := .inr (.inl k)
  injective := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  symbol _ := Equiv.refl _

def state₁ (a b : FinTM2) (A B C : Type) : State a.σ (Control a b A B C) where
  embed s := (s, b.initialState, none, none)
  project := Prod.fst
  project_embed _ := rfl

def state₂ (a b : FinTM2) (A B C : Type) : State b.σ (Control a b A B C) where
  embed s := (a.initialState, s, none, none)
  project s := s.2.1
  project_embed _ := rfl

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def go (a b : FinTM2) (label : Label a b) :
    TM2.Stmt (alphabet a b A B C) (Label a b) (Control a b A B C) :=
  .load (fun _ => initial a b) (.goto (fun _ => label))

def program (a b : FinTM2) (input₁ : a.Γ a.k₀ ≃ A) (input₂ : b.Γ b.k₀ ≃ A)
    (output₁ : a.Γ a.k₁ ≃ B) (output₂ : b.Γ b.k₁ ≃ C) (default : A) :
    Label a b → TM2.Stmt (alphabet a b A B C) (Label a b) (Control a b A B C)
  | .inl label => FramedEmbedding.compile (stacks₁ a b A B C) (state₁ a b A B C)
      Sum.inl (.inr (.inl b.main)) (a.m label)
  | .inr (.inl label) => FramedEmbedding.compile (stacks₂ a b A B C) (state₂ a b A B C)
      (fun l => .inr (.inl l)) (.inr (.inr .collectLeft)) (b.m label)
  | .inr (.inr .scan) => .pop (.inr (.inr .input))
      (fun _ head => (a.initialState, b.initialState, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.push (.inr (.inr .temporary)) (fun state => state.2.2.1.getD default)
          (go a b (.inr (.inr .scan))))
        (go a b (.inr (.inr .duplicate))))
  | .inr (.inr .duplicate) => .pop (.inr (.inr .temporary))
      (fun _ head => (a.initialState, b.initialState, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.push (.inl a.k₀) (fun state => input₁.symm (state.2.2.1.getD default))
          (.push (.inr (.inl b.k₀)) (fun state => input₂.symm (state.2.2.1.getD default))
            (go a b (.inr (.inr .duplicate)))))
        (go a b (.inl a.main)))
  | .inr (.inr .collectLeft) => .pop (.inl a.k₁)
      (fun _ head => (a.initialState, b.initialState, none, head.map (fun x => .left (output₁ x))))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr (.inr .joined)) (fun state => state.2.2.2.getD .separator)
          (go a b (.inr (.inr .collectLeft))))
        (.push (.inr (.inr .joined)) (fun _ => .separator)
          (go a b (.inr (.inr .collectRight)))))
  | .inr (.inr .collectRight) => .pop (.inr (.inl b.k₁))
      (fun _ head => (a.initialState, b.initialState, none, head.map (fun x => .right (output₂ x))))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr (.inr .joined)) (fun state => state.2.2.2.getD .separator)
          (go a b (.inr (.inr .collectRight))))
        (go a b (.inr (.inr .reverse))))
  | .inr (.inr .reverse) => .pop (.inr (.inr .joined))
      (fun _ head => (a.initialState, b.initialState, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr (.inr .output)) (fun state => state.2.2.2.getD .separator)
          (go a b (.inr (.inr .reverse))))
        (.load (fun _ => initial a b) .halt))

def computer (a b : FinTM2) (input₁ : a.Γ a.k₀ ≃ A) (input₂ : b.Γ b.k₀ ≃ A)
    (output₁ : a.Γ a.k₁ ≃ B) (output₂ : b.Γ b.k₁ ≃ C) (default : A) : FinTM2 := by
  letI := a.kFin
  letI := b.kFin
  letI := a.ΛFin
  letI := b.ΛFin
  letI := a.σFin
  letI := b.σFin
  exact {
    K := Index a b
    k₀ := .inr (.inr .input)
    k₁ := .inr (.inr .output)
    Γ := alphabet a b A B C
    Γk₀Fin := inferInstanceAs (Fintype A)
    Λ := Label a b
    main := .inr (.inr .scan)
    σ := Control a b A B C
    initialState := initial a b
    m := program a b input₁ input₂ output₁ output₂ default
  }

def joinedStacks (a b : FinTM2) (left : ∀ k, List (a.Γ k)) (right : ∀ k, List (b.Γ k))
    (input temporary : List A) (joined output : List (ProductMachine.Symbol B C)) :
    ∀ k, List (alphabet a b A B C k)
  | .inl k => left k
  | .inr (.inl k) => right k
  | .inr (.inr .input) => input
  | .inr (.inr .temporary) => temporary
  | .inr (.inr .joined) => joined
  | .inr (.inr .output) => output

def inputStacks (tm : FinTM2) (input : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  Function.update (fun _ => []) tm.k₀ input

def outputStacks (tm : FinTM2) (output : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  Function.update (fun _ => []) tm.k₁ output

variable (a b : FinTM2) (input₁ : a.Γ a.k₀ ≃ A) (input₂ : b.Γ b.k₀ ≃ A)
variable (output₁ : a.Γ a.k₁ ≃ B) (output₂ : b.Γ b.k₁ ≃ C) (default : A)

def cfg (label : Label a b) (left : ∀ k, List (a.Γ k)) (right : ∀ k, List (b.Γ k))
    (input temporary : List A) (joined output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).Cfg where
  l := some label
  var := initial a b
  stk := joinedStacks a b left right input temporary joined output

def scanCfg (input temporary : List A) :=
  cfg a b input₁ input₂ output₁ output₂ default (.inr (.inr .scan))
    (fun _ => []) (fun _ => []) input temporary [] []

def duplicateCfg (temporary : List A) (left : List (a.Γ a.k₀)) (right : List (b.Γ b.k₀)) :=
  cfg a b input₁ input₂ output₁ output₂ default (.inr (.inr .duplicate))
    (inputStacks a left) (inputStacks b right) [] temporary [] []

def resultCfg (label : WorkLabel) (left : List (a.Γ a.k₁)) (right : List (b.Γ b.k₁))
    (joined output : List (ProductMachine.Symbol B C)) :=
  cfg a b input₁ input₂ output₁ output₂ default (.inr (.inr label))
    (outputStacks a left) (outputStacks b right) [] [] joined output

theorem init_eq_cfg (input : List A) :
    initList (computer a b input₁ input₂ output₁ output₂ default) input =
      scanCfg a b input₁ input₂ output₁ output₂ default input [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => rfl
    | inr k => cases k with
      | inl k => rfl
      | inr k => cases k <;> rfl

theorem scan_cons_step (head : A) (input temporary : List A) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (scanCfg a b input₁ input₂ output₁ output₂ default (head :: input) temporary) =
      some (scanCfg a b input₁ input₂ output₁ output₂ default input (head :: temporary)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => rfl
    | inr k => cases k with
      | inl k => rfl
      | inr k => cases k <;> rfl

theorem scan_nil_step (temporary : List A) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (scanCfg a b input₁ input₂ output₁ output₂ default [] temporary) =
      some (duplicateCfg a b input₁ input₂ output₁ output₂ default temporary [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k => simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks,
        TM2.stepAux, go]
    | inr k => cases k with
      | inl k => simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks,
          TM2.stepAux, go]
      | inr k => cases k <;> simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]

theorem duplicate_cons_step (head : A) (temporary : List A)
    (left : List (a.Γ a.k₀)) (right : List (b.Γ b.k₀)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (duplicateCfg a b input₁ input₂ output₁ output₂ default (head :: temporary) left right) =
      some (duplicateCfg a b input₁ input₂ output₁ output₂ default temporary
        (input₁.symm head :: left) (input₂.symm head :: right)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = a.k₀
      · subst k; simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
      · simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go, hk]
    | inr k => cases k with
      | inl k =>
        by_cases hk : k = b.k₀
        · subst k; simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
        · simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, TM2.stepAux, go, hk]
      | inr k => cases k <;> simp [computer, program, duplicateCfg, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]

theorem duplicate_nil_step (left : List (a.Γ a.k₀)) (right : List (b.Γ b.k₀)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (duplicateCfg a b input₁ input₂ output₁ output₂ default [] left right) =
      some (cfg a b input₁ input₂ output₁ output₂ default (.inl a.main)
        (inputStacks a left) (inputStacks b right) [] [] [] []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k => simp [computer, program, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
    | inr k => cases k with
      | inl k => simp [computer, program, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]
      | inr k => cases k <;> simp [computer, program, cfg, joinedStacks, inputStacks, go, initial, TM2.stepAux]

theorem collectLeft_cons_step (head : a.Γ a.k₁) (left : List (a.Γ a.k₁))
    (right : List (b.Γ b.k₁)) (joined output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .collectLeft (head :: left) right joined output) =
      some (resultCfg a b input₁ input₂ output₁ output₂ default .collectLeft left right
        (.left (output₁ head) :: joined) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = a.k₁
      · subst k; simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
      · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, hk]
    | inr k => cases k with
      | inl k => simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
      | inr k => cases k <;> simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]

theorem collectLeft_nil_step (right : List (b.Γ b.k₁)) (joined output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .collectLeft [] right joined output) =
      some (resultCfg a b input₁ input₂ output₁ output₂ default .collectRight [] right
        (.separator :: joined) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k =>
      by_cases hk : k = a.k₁
      · subst k; simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
      · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, hk]
    | inr k => cases k with
      | inl k => simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
      | inr k => cases k <;> simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]

theorem collectRight_cons_step (head : b.Γ b.k₁) (right : List (b.Γ b.k₁))
    (joined output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .collectRight [] (head :: right) joined output) =
      some (resultCfg a b input₁ input₂ output₁ output₂ default .collectRight [] right
        (.right (output₂ head) :: joined) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k => simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
    | inr k => cases k with
      | inl k =>
        by_cases hk : k = b.k₁
        · subst k; simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
        · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, hk]
      | inr k => cases k <;> simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]

theorem collectRight_nil_step (joined output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .collectRight [] [] joined output) =
      some (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] [] joined output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k => simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
    | inr k => cases k with
      | inl k =>
        by_cases hk : k = b.k₁
        · subst k; simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
        · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, TM2.stepAux, go, hk]
      | inr k => cases k <;> simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]

theorem reverse_cons_step (head : ProductMachine.Symbol B C) (joined output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] [] (head :: joined) output) =
      some (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] [] joined (head :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
  · funext k; cases k with
    | inl k => simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
    | inr k => cases k with
      | inl k => simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]
      | inr k => cases k <;> simp [computer, program, resultCfg, cfg, joinedStacks, outputStacks, go, initial, TM2.stepAux]

theorem reverse_nil_step (output : List (ProductMachine.Symbol B C)) :
    (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] [] [] output) =
      some (haltList (computer a b input₁ input₂ output₁ output₂ default) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · simp [computer, program, joinedStacks, outputStacks, go, initial, haltList, TM2.stepAux]
  · simp [computer, program, joinedStacks, outputStacks, go, initial, haltList, TM2.stepAux]
  · funext k; cases k with
    | inl k => simp [computer, program, joinedStacks, outputStacks, haltList, TM2.stepAux]
    | inr k => cases k with
      | inl k => simp [computer, program, joinedStacks, outputStacks, haltList, TM2.stepAux]
      | inr k => cases k <;> simp [computer, program, joinedStacks, outputStacks, go, initial, haltList, TM2.stepAux]

def scan_run (input temporary : List A) :
    EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (scanCfg a b input₁ input₂ output₁ output₂ default input temporary)
      (some (duplicateCfg a b input₁ input₂ output₁ output₂ default (input.reverse ++ temporary) [] []))
      (input.length + 1) := by
  induction input generalizing temporary with
  | nil => exact ⟨⟨1, scan_nil_step a b input₁ input₂ output₁ output₂ default temporary⟩, le_refl _⟩
  | cons head input ih =>
    let htail := ih (head :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      scan_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def duplicate_run (temporary : List A) (left : List (a.Γ a.k₀)) (right : List (b.Γ b.k₀)) :
    EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (duplicateCfg a b input₁ input₂ output₁ output₂ default temporary left right)
      (some (cfg a b input₁ input₂ output₁ output₂ default (.inl a.main)
        (inputStacks a (temporary.reverse.map input₁.symm ++ left))
        (inputStacks b (temporary.reverse.map input₂.symm ++ right)) [] [] [] []))
      (temporary.length + 1) := by
  induction temporary generalizing left right with
  | nil => exact ⟨⟨1, duplicate_nil_step a b input₁ input₂ output₁ output₂ default left right⟩, le_refl _⟩
  | cons head temporary ih =>
    let htail := ih (input₁.symm head :: left) (input₂.symm head :: right)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      duplicate_cons_step, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def collectLeft_run (left : List (a.Γ a.k₁)) (right : List (b.Γ b.k₁))
    (joined output : List (ProductMachine.Symbol B C)) :
    EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .collectLeft left right joined output)
      (some (resultCfg a b input₁ input₂ output₁ output₂ default .collectRight [] right
        (.separator :: (left.map (fun x => .left (output₁ x))).reverse ++ joined) output))
      (left.length + 1) := by
  induction left generalizing joined with
  | nil => exact ⟨⟨1, collectLeft_nil_step a b input₁ input₂ output₁ output₂ default right joined output⟩, le_refl _⟩
  | cons head left ih =>
    let htail := ih (.left (output₁ head) :: joined)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      collectLeft_cons_step, List.map_cons, List.reverse_cons, List.cons_append, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def collectRight_run (right : List (b.Γ b.k₁)) (joined output : List (ProductMachine.Symbol B C)) :
    EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .collectRight [] right joined output)
      (some (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] []
        ((right.map (fun x => .right (output₂ x))).reverse ++ joined) output))
      (right.length + 1) := by
  induction right generalizing joined with
  | nil => exact ⟨⟨1, collectRight_nil_step a b input₁ input₂ output₁ output₂ default joined output⟩, le_refl _⟩
  | cons head right ih =>
    let htail := ih (.right (output₂ head) :: joined)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      collectRight_cons_step, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def reverse_run (joined output : List (ProductMachine.Symbol B C)) :
    EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] [] joined output)
      (some (haltList (computer a b input₁ input₂ output₁ output₂ default) (joined.reverse ++ output)))
      (joined.length + 1) := by
  induction joined generalizing output with
  | nil => exact ⟨⟨1, reverse_nil_step a b input₁ input₂ output₁ output₂ default output⟩, le_refl _⟩
  | cons head joined ih =>
    let htail := ih (head :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

omit [Fintype A] [Fintype B] [Fintype C] in
theorem fill₁ (left : ∀ k, List (a.Γ k)) (right : ∀ k, List (b.Γ k))
    (input temporary : List A) (joined output : List (ProductMachine.Symbol B C)) :
    FramedEmbedding.fill (stacks₁ a b A B C) left
      (joinedStacks a b (fun _ => []) right input temporary joined output) =
      joinedStacks a b left right input temporary joined output := by
  funext k
  cases k with
  | inl k =>
    have h := FramedEmbedding.fill_index (stacks₁ a b A B C) left
      (joinedStacks a b (fun _ => []) right input temporary joined output) k
    change FramedEmbedding.fill (stacks₁ a b A B C) left
      (joinedStacks a b (fun _ => []) right input temporary joined output) (.inl k) = (left k).map id at h
    simpa only [List.map_id, joinedStacks] using h
  | inr k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem fill₂ (left : ∀ k, List (a.Γ k)) (right : ∀ k, List (b.Γ k))
    (input temporary : List A) (joined output : List (ProductMachine.Symbol B C)) :
    FramedEmbedding.fill (stacks₂ a b A B C) right
      (joinedStacks a b left (fun _ => []) input temporary joined output) =
      joinedStacks a b left right input temporary joined output := by
  funext k
  cases k with
  | inl k =>
    rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
    rfl
  | inr k => cases k with
    | inl k =>
      have h := FramedEmbedding.fill_index (stacks₂ a b A B C) right
        (joinedStacks a b left (fun _ => []) input temporary joined output) k
      change FramedEmbedding.fill (stacks₂ a b A B C) right
        (joinedStacks a b left (fun _ => []) input temporary joined output)
        (.inr (.inl k)) = (right k).map id at h
      simpa only [List.map_id, joinedStacks] using h
    | inr k =>
      rw [FramedEmbedding.fill_outside _ _ _ _ (by rintro ⟨j, h⟩; cases h)]
      cases k <;> rfl

theorem lifted_initial₁ (input : List (a.Γ a.k₀)) (right : ∀ k, List (b.Γ k)) :
    FramedEmbedding.liftCfg (stacks₁ a b A B C) (state₁ a b A B C)
      Sum.inl (.inr (.inl b.main)) (joinedStacks a b (fun _ => []) right [] [] [] [])
      (initList a input) =
      cfg a b input₁ input₂ output₁ output₂ default (.inl a.main)
        (inputStacks a input) right [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (initList a input).stk _ = _
    rw [fill₁, MachineEmbedding.initList_stk_update]
    rfl

theorem lifted_halt₁ (output : List (a.Γ a.k₁)) (right : ∀ k, List (b.Γ k)) :
    FramedEmbedding.liftCfg (stacks₁ a b A B C) (state₁ a b A B C)
      Sum.inl (.inr (.inl b.main)) (joinedStacks a b (fun _ => []) right [] [] [] [])
      (haltList a output) =
      cfg a b input₁ input₂ output₁ output₂ default (.inr (.inl b.main))
        (outputStacks a output) right [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (haltList a output).stk _ = _
    rw [fill₁, MachineEmbedding.haltList_stk_update]
    rfl

theorem lifted_initial₂ (input : List (b.Γ b.k₀)) (left : ∀ k, List (a.Γ k)) :
    FramedEmbedding.liftCfg (stacks₂ a b A B C) (state₂ a b A B C)
      (fun label => .inr (.inl label)) (.inr (.inr .collectLeft))
      (joinedStacks a b left (fun _ => []) [] [] [] []) (initList b input) =
      cfg a b input₁ input₂ output₁ output₂ default (.inr (.inl b.main))
        left (inputStacks b input) [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (initList b input).stk _ = _
    rw [fill₂, MachineEmbedding.initList_stk_update]
    rfl

theorem lifted_halt₂ (output : List (b.Γ b.k₁)) (left : ∀ k, List (a.Γ k)) :
    FramedEmbedding.liftCfg (stacks₂ a b A B C) (state₂ a b A B C)
      (fun label => .inr (.inl label)) (.inr (.inr .collectLeft))
      (joinedStacks a b left (fun _ => []) [] [] [] []) (haltList b output) =
      cfg a b input₁ input₂ output₁ output₂ default (.inr (.inr .collectLeft))
        left (outputStacks b output) [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · change FramedEmbedding.fill _ (haltList b output).stk _ = _
    rw [fill₂, MachineEmbedding.haltList_stk_update]
    rfl

noncomputable def sources_run (input : List A) (left : List (a.Γ a.k₁)) (right : List (b.Γ b.k₁))
    (m n : ℕ)
    (ha : TM2OutputsInTime a (input.map input₁.symm) (some left) m)
    (hb : TM2OutputsInTime b (input.map input₂.symm) (some right) n) :
    EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (cfg a b input₁ input₂ output₁ output₂ default (.inl a.main)
        (inputStacks a (input.map input₁.symm)) (inputStacks b (input.map input₂.symm)) [] [] [] [])
      (some (resultCfg a b input₁ input₂ output₁ output₂ default .collectLeft left right [] [])) (n + m) := by
  have ha' := FramedEmbedding.run (stacks₁ a b A B C) (state₁ a b A B C)
    Sum.inl (.inr (.inl b.main)) a.m (program a b input₁ input₂ output₁ output₂ default)
    (fun _ => rfl)
    (joinedStacks a b (fun _ => []) (inputStacks b (input.map input₂.symm)) [] [] [] []) _ _ _ ha
  rw [lifted_initial₁, lifted_halt₁] at ha'
  have hb' := FramedEmbedding.run (stacks₂ a b A B C) (state₂ a b A B C)
    (fun label => .inr (.inl label)) (.inr (.inr .collectLeft)) b.m
    (program a b input₁ input₂ output₁ output₂ default) (fun _ => rfl)
    (joinedStacks a b (outputStacks a left) (fun _ => []) [] [] [] []) _ _ _ hb
  rw [lifted_initial₂, lifted_halt₂] at hb'
  exact EvalsToInTime.trans _ _ _ _ _ _ ha' hb'

noncomputable def computer_outputs (input : List A) (left : List (a.Γ a.k₁)) (right : List (b.Γ b.k₁))
    (m n : ℕ)
    (ha : TM2OutputsInTime a (input.map input₁.symm) (some left) m)
    (hb : TM2OutputsInTime b (input.map input₂.symm) (some right) n) :
    TM2OutputsInTime (computer a b input₁ input₂ output₁ output₂ default) input
      (some (ProductMachine.encode (left.map output₁) (right.map output₂)))
      (m + n + 2 * input.length + 2 * (left.length + right.length) + 10) := by
  have hs : EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (initList (computer a b input₁ input₂ output₁ output₂ default) input)
      (some (duplicateCfg a b input₁ input₂ output₁ output₂ default input.reverse [] [])) (input.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using scan_run a b input₁ input₂ output₁ output₂ default input []
  have hd : EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (duplicateCfg a b input₁ input₂ output₁ output₂ default input.reverse [] [])
      (some (cfg a b input₁ input₂ output₁ output₂ default (.inl a.main)
        (inputStacks a (input.map input₁.symm)) (inputStacks b (input.map input₂.symm)) [] [] [] []))
      (input.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      duplicate_run a b input₁ input₂ output₁ output₂ default input.reverse [] []
  have hsource := sources_run a b input₁ input₂ output₁ output₂ default input left right m n ha hb
  have hl := collectLeft_run a b input₁ input₂ output₁ output₂ default left right [] []
  have hr := collectRight_run a b input₁ input₂ output₁ output₂ default right
    (.separator :: (left.map (fun x => .left (output₁ x))).reverse ++ []) []
  have hrev : EvalsToInTime (computer a b input₁ input₂ output₁ output₂ default).step
      (resultCfg a b input₁ input₂ output₁ output₂ default .reverse [] []
        ((right.map (fun x => .right (output₂ x))).reverse ++
          (.separator :: (left.map (fun x => .left (output₁ x))).reverse ++ [])) [])
      (some (haltList (computer a b input₁ input₂ output₁ output₂ default)
        (ProductMachine.encode (left.map output₁) (right.map output₂))))
      (left.length + right.length + 2) := by
    have hword : ((right.map (fun x => ProductMachine.Symbol.right (output₂ x))).reverse ++
        (ProductMachine.Symbol.separator :: (left.map (fun x => ProductMachine.Symbol.left (output₁ x))).reverse ++ [])).reverse =
        ProductMachine.encode (left.map output₁) (right.map output₂) := by
      simp [ProductMachine.encode, List.reverse_append, List.reverse_cons, List.map_map, List.append_assoc, Function.comp_def]
    have hlength : ((right.map (fun x => ProductMachine.Symbol.right (output₂ x))).reverse ++
        (ProductMachine.Symbol.separator :: (left.map (fun x => ProductMachine.Symbol.left (output₁ x))).reverse ++ [])).length + 1 =
        left.length + right.length + 2 := by simp; omega
    have h := reverse_run a b input₁ input₂ output₁ output₂ default
      ((right.map (fun x => .right (output₂ x))).reverse ++
        (.separator :: (left.map (fun x => .left (output₁ x))).reverse ++ [])) []
    rw [hword, hlength] at h
    simpa only [List.append_nil] using h
  let h1 := EvalsToInTime.trans _ _ _ _ _ _ hs hd
  let h2 := EvalsToInTime.trans _ _ _ _ _ _ h1 hsource
  let h3 := EvalsToInTime.trans _ _ _ _ _ _ h2 hl
  let h4 := EvalsToInTime.trans _ _ _ _ _ _ h3 hr
  let h := EvalsToInTime.trans _ _ _ _ _ _ h4 hrev
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

end FanoutMachine

/-- Checked finite-machine pairing closure, with concrete input duplication
and output concatenation. Intermediate lengths are bounded by the actual
source programs' finite push counts. -/
noncomputable def fanoutComputableInPolyTime {A B C : Type}
    {ea : FinEncoding A} {eb : FinEncoding B} {ec : FinEncoding C}
    {f : A → B} {g : A → C} (default : ea.Γ)
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime ea ec g) :
    TM2ComputableInPolyTime ea (ProductMachine.encoding eb ec) (fun x => (f x, g x)) := by
  letI := ea.ΓFin
  letI := eb.ΓFin
  letI := ec.ΓFin
  let M := FanoutMachine.computer hf.tm hg.tm hf.inputAlphabet hg.inputAlphabet
    hf.outputAlphabet hg.outputAlphabet default
  refine {
    tm := M
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 6 * Polynomial.X +
      Polynomial.C (1 + 2 * MachineComposition.pushBound hf.tm) * hf.time +
      Polynomial.C (1 + 2 * MachineComposition.pushBound hg.tm) * hg.time + 10
    outputsFun := ?_
  }
  intro x
  have h := FanoutMachine.computer_outputs hf.tm hg.tm hf.inputAlphabet hg.inputAlphabet
    hf.outputAlphabet hg.outputAlphabet default (ea.encode x)
    ((eb.encode (f x)).map hf.outputAlphabet.symm) ((ec.encode (g x)).map hg.outputAlphabet.symm)
    _ _ (hf.outputsFun x) (hg.outputsFun x)
  have hleft := MachineComposition.outputsInTime_length hf.tm _ _ _ (hf.outputsFun x)
  have hright := MachineComposition.outputsInTime_length hg.tm _ _ _ (hg.outputsFun x)
  simp only [List.length_map] at hleft hright
  change TM2OutputsInTime M ((ea.encode x).map id)
    (some (((ProductMachine.encoding eb ec).encode (f x, g x)).map id)) _
  simp only [List.map_id]
  have h' : TM2OutputsInTime M (ea.encode x)
      (some ((ProductMachine.encoding eb ec).encode (f x, g x)))
      (hf.time.eval (ea.encode x).length + hg.time.eval (ea.encode x).length +
        2 * (ea.encode x).length +
        2 * ((eb.encode (f x)).length + (ec.encode (g x)).length) + 10) := by
    simpa only [List.map_map, Equiv.apply_symm_apply, List.map_id, List.map_id', Function.comp_def,
      List.length_map, ProductMachine.encoding] using h
  refine ⟨h'.toEvalsTo, h'.steps_le_m.trans ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,     Polynomial.eval_C, Polynomial.eval_X]
  nlinarith only [hleft, hright]

end ImpDichotomy.Complexity

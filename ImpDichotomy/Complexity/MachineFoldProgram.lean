import ImpDichotomy.Complexity.MachineFoldEncoding
import ImpDichotomy.Complexity.MachineFramedEmbedding

/-!
# Concrete framed fold program

The accumulator and current argument are words on stacks. Each source call
receives a freshly constructed tagged pair, even when its own input and
output stack indices coincide. The list suffix stays outside the source
stack image throughout the call.
-/

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition MachineEmbedding

inductive WorkStack
  | input | reversedList | queue | argument | temporary | accumulator
  deriving DecidableEq, Fintype

inductive WorkLabel
  | scanList | scanState | restoreList | restoreState | collect
  | drainState | restoreRight | restoreLeft | gatherState
  deriving DecidableEq, Fintype

abbrev InputSymbol (A B : Type) := ProductMachine.Symbol (ListSymbol A) B
abbrev Index (tm : FinTM2) := tm.K ⊕ WorkStack
abbrev Label (tm : FinTM2) := tm.Λ ⊕ WorkLabel
abbrev WorkControl (A B : Type) := Option (InputSymbol A B) × (Option (ListSymbol A) × Option B)
abbrev Control (tm : FinTM2) (A B : Type) := tm.σ × WorkControl A B

def workAlphabet (A B : Type) : WorkStack → Type
  | .input => InputSymbol A B
  | .reversedList | .queue | .argument => ListSymbol A
  | .temporary | .accumulator => B

def alphabet (tm : FinTM2) (A B : Type) : Index tm → Type
  | .inl k => tm.Γ k
  | .inr k => workAlphabet A B k

def initial (tm : FinTM2) {A B : Type} : Control tm A B :=
  (tm.initialState, none, none, none)

def sourceStacks (tm : FinTM2) (A B : Type) : Stacks tm.Γ (alphabet tm A B) where
  index := Sum.inl
  injective := Sum.inl_injective
  symbol _ := Equiv.refl _

def sourceState (tm : FinTM2) (A B : Type) : State tm.σ (Control tm A B) where
  embed s := (s, none, none, none)
  project := Prod.fst
  project_embed _ := rfl

def isData {A : Type} : ListSymbol A → Bool
  | .data _ => true
  | .separator => false

def argumentLetter {A B : Type} : ListSymbol A → ProductMachine.Symbol A B
  | .data a => .left a
  | .separator => .separator

variable {A B : Type} [Fintype A] [Fintype B]

def go (tm : FinTM2) (label : Label tm) :
    TM2.Stmt (alphabet tm A B) (Label tm) (Control tm A B) :=
  .load (fun _ => initial tm) (.goto (fun _ => label))

def program (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ ProductMachine.Symbol A B)
    (outputAlphabet : tm.Γ tm.k₁ ≃ B) (default : B) :
    Label tm → TM2.Stmt (alphabet tm A B) (Label tm) (Control tm A B)
  | .inl label => FramedEmbedding.compile (sourceStacks tm A B) (sourceState tm A B)
      Sum.inl (.inr .gatherState) (tm.m label)
  | .inr .scanList => .pop (.inr .input)
      (fun _ token => (tm.initialState, token, none, none))
      (.branch (fun state => (state.2.1.bind ProductMachine.leftLetter).isSome)
        (.push (.inr .reversedList)
          (fun state => (state.2.1.bind ProductMachine.leftLetter).getD .separator)
          (go tm (.inr .scanList)))
        (go tm (.inr .scanState)))
  | .inr .scanState => .pop (.inr .input)
      (fun _ token => (tm.initialState, none, none, token.bind ProductMachine.rightLetter))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr .temporary) (fun state => state.2.2.2.getD default) (go tm (.inr .scanState)))
        (go tm (.inr .restoreList)))
  | .inr .restoreList => .pop (.inr .reversedList)
      (fun _ head => (tm.initialState, none, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.push (.inr .queue) (fun state => state.2.2.1.getD .separator) (go tm (.inr .restoreList)))
        (go tm (.inr .restoreState)))
  | .inr .restoreState => .pop (.inr .temporary)
      (fun _ head => (tm.initialState, none, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr .accumulator) (fun state => state.2.2.2.getD default) (go tm (.inr .restoreState)))
        (go tm (.inr .collect)))
  | .inr .collect => .pop (.inr .queue)
      (fun _ head => (tm.initialState, none, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.branch (fun state => isData (state.2.2.1.getD .separator))
          (.push (.inr .argument) (fun state => state.2.2.1.getD .separator) (go tm (.inr .collect)))
          (go tm (.inr .drainState)))
        (.load (fun _ => initial tm) .halt))
  | .inr .drainState => .pop (.inr .accumulator)
      (fun _ head => (tm.initialState, none, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr .temporary) (fun state => state.2.2.2.getD default) (go tm (.inr .drainState)))
        (go tm (.inr .restoreRight)))
  | .inr .restoreRight => .pop (.inr .temporary)
      (fun _ head => (tm.initialState, none, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inl tm.k₀) (fun state => inputAlphabet.symm (.right (state.2.2.2.getD default)))
          (go tm (.inr .restoreRight)))
        (.push (.inl tm.k₀) (fun _ => inputAlphabet.symm .separator) (go tm (.inr .restoreLeft))))
  | .inr .restoreLeft => .pop (.inr .argument)
      (fun _ head => (tm.initialState, none, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.push (.inl tm.k₀) (fun state => inputAlphabet.symm (argumentLetter (state.2.2.1.getD .separator)))
          (go tm (.inr .restoreLeft)))
        (go tm (.inl tm.main)))
  | .inr .gatherState => .pop (.inl tm.k₁)
      (fun _ head => (tm.initialState, none, none, head.map outputAlphabet))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr .temporary) (fun state => state.2.2.2.getD default) (go tm (.inr .gatherState)))
        (go tm (.inr .restoreState)))

def computer (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ ProductMachine.Symbol A B)
    (outputAlphabet : tm.Γ tm.k₁ ≃ B) (default : B) : FinTM2 := by
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  exact {
    K := Index tm
    k₀ := .inr .input
    k₁ := .inr .accumulator
    Γ := alphabet tm A B
    Γk₀Fin := inferInstanceAs (Fintype (InputSymbol A B))
    Λ := Label tm
    main := .inr .scanList
    σ := Control tm A B
    initialState := initial tm
    m := program tm inputAlphabet outputAlphabet default
  }

def joinedStacks (tm : FinTM2) (source : ∀ k, List (tm.Γ k)) (input : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    ∀ k, List (alphabet tm A B k)
  | .inl k => source k
  | .inr .input => input
  | .inr .reversedList => reversedList
  | .inr .queue => queue
  | .inr .argument => argument
  | .inr .temporary => temporary
  | .inr .accumulator => accumulator

def inputStacks (tm : FinTM2) (input : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  Function.update (fun _ => []) tm.k₀ input

def outputStacks (tm : FinTM2) (output : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  Function.update (fun _ => []) tm.k₁ output

variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ ProductMachine.Symbol A B)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ B) (default : B)

def cfg (label : Label tm) (source : ∀ k, List (tm.Γ k)) (input : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :
    (computer tm inputAlphabet outputAlphabet default).Cfg where
  l := some label
  var := initial tm
  stk := joinedStacks tm source input reversedList queue argument temporary accumulator

def emptyCfg (label : WorkLabel) (input : List (InputSymbol A B))
    (reversedList queue argument : List (ListSymbol A)) (temporary accumulator : List B) :=
  cfg tm inputAlphabet outputAlphabet default (.inr label) (fun _ => [])
    input reversedList queue argument temporary accumulator

def callCfg (label : Label tm) (sourceInput : List (tm.Γ tm.k₀))
    (queue argument : List (ListSymbol A)) (temporary accumulator : List B) :=
  cfg tm inputAlphabet outputAlphabet default label (inputStacks tm sourceInput)
    [] [] queue argument temporary accumulator

def resultCfg (sourceOutput : List (tm.Γ tm.k₁)) (queue : List (ListSymbol A)) (temporary : List B) :=
  cfg tm inputAlphabet outputAlphabet default (.inr .gatherState) (outputStacks tm sourceOutput)
    [] [] queue [] temporary []

theorem init_eq_cfg (input : List (InputSymbol A B)) :
    initList (computer tm inputAlphabet outputAlphabet default) input =
      emptyCfg tm inputAlphabet outputAlphabet default .scanList input [] [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl

end ImpDichotomy.Complexity.FoldMachine

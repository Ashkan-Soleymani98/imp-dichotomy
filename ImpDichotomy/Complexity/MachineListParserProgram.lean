import ImpDichotomy.Complexity.MachinePrefixResultEncoding
import ImpDichotomy.Complexity.MachineFramedEmbedding

/-!
# Concrete program for prefix-list parsing

The source element parser runs only after the outer true list marker has
been consumed. Accumulated words stay on frame stacks and are discarded
completely on failure. No value or list is held in finite control.
-/

namespace ImpDichotomy.Complexity.ListParserMachine

open Turing Computability MachineComposition MachineEmbedding PrefixParserMachine

inductive WorkStack
  | accumulator | temporary | output
  deriving DecidableEq, Fintype

inductive WorkLabel
  | flag | inspect | element | suffix | restoreInput
  | drainFinalSuffix | restoreFinalSuffix | finishList | fail
  deriving DecidableEq, Fintype

abbrev Index (tm : FinTM2) := tm.K ⊕ WorkStack
abbrev Label (tm : FinTM2) := tm.Λ ⊕ WorkLabel
abbrev WorkControl (A : Type) := Option Bool × Option (ResultSymbol A)
abbrev Control (tm : FinTM2) (A : Type) := tm.σ × WorkControl A

def workAlphabet (A : Type) : WorkStack → Type
  | .accumulator => FoldMachine.ListSymbol A
  | .temporary => Bool
  | .output => ResultSymbol (FoldMachine.ListSymbol A)

def alphabet (tm : FinTM2) (A : Type) : Index tm → Type
  | .inl k => tm.Γ k
  | .inr k => workAlphabet A k

def initial (tm : FinTM2) {A : Type} : Control tm A := (tm.initialState, none, none)

def sourceStacks (tm : FinTM2) (A : Type) : Stacks tm.Γ (alphabet tm A) where
  index := Sum.inl
  injective := Sum.inl_injective
  symbol _ := Equiv.refl _

def sourceState (tm : FinTM2) (A : Type) : State tm.σ (Control tm A) where
  embed s := (s, none, none)
  project := Prod.fst
  project_embed _ := rfl

variable {A : Type} [Fintype A]

def go (tm : FinTM2) (label : Label tm) : TM2.Stmt (alphabet tm A) (Label tm) (Control tm A) :=
  .load (fun _ => initial tm) (.goto (fun _ => label))

def program (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
    (outputAlphabet : tm.Γ tm.k₁ ≃ ResultSymbol A) :
    Label tm → TM2.Stmt (alphabet tm A) (Label tm) (Control tm A)
  | .inl label => FramedEmbedding.compile (sourceStacks tm A) (sourceState tm A)
      Sum.inl (.inr .inspect) (tm.m label)
  | .inr .flag => .pop (.inl tm.k₀)
      (fun _ head => (tm.initialState, head.map inputAlphabet, none))
      (.branch (fun state => state.2.1.isSome)
        (.branch (fun state => state.2.1.getD false)
          (go tm (.inl tm.main)) (go tm (.inr .drainFinalSuffix)))
        (go tm (.inr .fail)))
  | .inr .inspect => .pop (.inl tm.k₁)
      (fun _ head => (tm.initialState, none, head.map outputAlphabet))
      (.branch (fun state => isSuccess state.2.2)
        (go tm (.inr .element)) (go tm (.inr .fail)))
  | .inr .element => .pop (.inl tm.k₁)
      (fun _ head => (tm.initialState, none, head.map outputAlphabet))
      (.branch (fun state => isElement state.2.2)
        (.push (.inr .accumulator) (fun state => elementLetter state.2.2) (go tm (.inr .element)))
        (.push (.inr .accumulator) (fun _ => .separator) (go tm (.inr .suffix))))
  | .inr .suffix => .pop (.inl tm.k₁)
      (fun _ head => (tm.initialState, none, head.map outputAlphabet))
      (.branch (fun state => (suffixBit state.2.2).isSome)
        (.push (.inr .temporary) (fun state => (suffixBit state.2.2).getD false) (go tm (.inr .suffix)))
        (go tm (.inr .restoreInput)))
  | .inr .restoreInput => .pop (.inr .temporary)
      (fun _ head => (tm.initialState, head, none))
      (.branch (fun state => state.2.1.isSome)
        (.push (.inl tm.k₀) (fun state => inputAlphabet.symm (state.2.1.getD false)) (go tm (.inr .restoreInput)))
        (go tm (.inr .flag)))
  | .inr .drainFinalSuffix => .pop (.inl tm.k₀)
      (fun _ head => (tm.initialState, head.map inputAlphabet, none))
      (.branch (fun state => state.2.1.isSome)
        (.push (.inr .temporary) (fun state => state.2.1.getD false) (go tm (.inr .drainFinalSuffix)))
        (go tm (.inr .restoreFinalSuffix)))
  | .inr .restoreFinalSuffix => .pop (.inr .temporary)
      (fun _ head => (tm.initialState, head, none))
      (.branch (fun state => state.2.1.isSome)
        (.push (.inr .output) (fun state => .letter (.right (state.2.1.getD false)))
          (go tm (.inr .restoreFinalSuffix)))
        (.push (.inr .output) (fun _ => .letter .separator) (go tm (.inr .finishList))))
  | .inr .finishList => .pop (.inr .accumulator)
      (fun _ head => (tm.initialState, none, head.map frameToken))
      (.branch (fun state => state.2.2.isSome)
        (.push (.inr .output) (fun state => .letter (.left (elementLetter state.2.2)))
          (go tm (.inr .finishList)))
        (.push (.inr .output) (fun _ => .success) (.load (fun _ => initial tm) .halt)))
  | .inr .fail => .pop (.inr .accumulator)
      (fun _ head => (tm.initialState, none, head.map frameToken))
      (.branch (fun state => state.2.2.isSome) (go tm (.inr .fail))
        (.push (.inr .output) (fun _ => .failure) (.load (fun _ => initial tm) .halt)))

def computer (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
    (outputAlphabet : tm.Γ tm.k₁ ≃ ResultSymbol A) : FinTM2 := by
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  exact {
    K := Index tm
    k₀ := .inl tm.k₀
    k₁ := .inr .output
    Γ := alphabet tm A
    Γk₀Fin := tm.Γk₀Fin
    Λ := Label tm
    main := .inr .flag
    σ := Control tm A
    initialState := initial tm
    m := program tm inputAlphabet outputAlphabet
  }

def joinedStacks (tm : FinTM2) (source : ∀ k, List (tm.Γ k))
    (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) : ∀ k, List (alphabet tm A k)
  | .inl k => source k
  | .inr .accumulator => accumulator
  | .inr .temporary => temporary
  | .inr .output => output

def inputStacks (tm : FinTM2) (input : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  Function.update (fun _ => []) tm.k₀ input

def outputStacks (tm : FinTM2) (output : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  Function.update (fun _ => []) tm.k₁ output

variable (tm : FinTM2) (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
variable (outputAlphabet : tm.Γ tm.k₁ ≃ ResultSymbol A)

def cfg (label : Label tm) (source : ∀ k, List (tm.Γ k))
    (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :
    (computer tm inputAlphabet outputAlphabet).Cfg where
  l := some label
  var := initial tm
  stk := joinedStacks tm source accumulator temporary output

def inputCfg (label : Label tm) (input : Bits)
    (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :=
  cfg tm inputAlphabet outputAlphabet label (inputStacks tm (input.map inputAlphabet.symm)) accumulator temporary output

def outputCfg (label : WorkLabel) (sourceOutput : List (ResultSymbol A))
    (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :=
  cfg tm inputAlphabet outputAlphabet (.inr label)
    (outputStacks tm (sourceOutput.map outputAlphabet.symm)) accumulator temporary output

def emptyCfg (label : WorkLabel) (accumulator : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (ResultSymbol (FoldMachine.ListSymbol A))) :=
  cfg tm inputAlphabet outputAlphabet (.inr label) (fun _ => []) accumulator temporary output

end ImpDichotomy.Complexity.ListParserMachine

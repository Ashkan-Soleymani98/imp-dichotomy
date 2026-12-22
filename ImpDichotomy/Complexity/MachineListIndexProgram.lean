import ImpDichotomy.Complexity.MachineListIndexEncoding
import ImpDichotomy.Complexity.MachineFramedEmbedding
import ImpDichotomy.Complexity.MachineFoldProgram

/-!
# Actual finite program for list-index lookup

Each nonzero-index iteration consumes one entire delimited item before
executing binary predecessor. Exhaustion aborts and clears the counter.
Selecting an item retains its word, discards the suffix, and emits success.
-/

namespace ImpDichotomy.Complexity.ListIndexMachine

open Turing Computability MachineComposition MachineEmbedding

inductive WorkStack
  | input | reversedList | queue | temporary | found | output
  deriving DecidableEq, Fintype

inductive WorkLabel
  | scanList | scanCounter | restoreList | restoreInitialCounter
  | check | skip | prepareCounter | drainCounter | restoreCounter
  | collectFound | cleanupSuffix | reverseFound | clearNone
  deriving DecidableEq, Fintype

abbrev InputSymbol (A : Type) := ProductMachine.Symbol (FoldMachine.ListSymbol A) Bool
abbrev Index := NatSubtractMachine.Stack ⊕ WorkStack
abbrev Label := NatSubtractMachine.Label ⊕ WorkLabel
abbrev WorkControl (A : Type) := Option (InputSymbol A) × (Option (FoldMachine.ListSymbol A) × Option Bool)
abbrev Control (A : Type) := NatAddMachine.Control × WorkControl A

def workAlphabet (A : Type) : WorkStack → Type
  | .input => InputSymbol A
  | .reversedList | .queue | .found => FoldMachine.ListSymbol A
  | .temporary => Bool
  | .output => FiniteFilterMachine.Symbol A

def alphabet (A : Type) : Index → Type
  | .inl k => NatSubtractMachine.alphabet k
  | .inr k => workAlphabet A k

def initial {A : Type} : Control A := (NatAddMachine.initial, none, none, none)

def sourceStacks (A : Type) : Stacks NatSubtractMachine.alphabet (alphabet A) where
  index := Sum.inl
  injective := Sum.inl_injective
  symbol _ := Equiv.refl _

def sourceState (A : Type) : State NatAddMachine.Control (Control A) where
  embed s := (s, none, none, none)
  project := Prod.fst
  project_embed _ := rfl

def foundLetter {A : Type} : FoldMachine.ListSymbol A → FiniteFilterMachine.Symbol A
  | .data a => .letter a
  | .separator => .failure

variable {A : Type} [Fintype A]

def go (label : Label) : TM2.Stmt (alphabet A) Label (Control A) :=
  .load (fun _ => initial) (.goto (fun _ => label))

def program : Label → TM2.Stmt (alphabet A) Label (Control A)
  | .inl label => FramedEmbedding.compile (sourceStacks A) (sourceState A)
      Sum.inl (.inr .check) ((NatSubtractMachine.computer false).m label)
  | .inr .scanList => .pop (.inr .input) (fun _ token => (NatAddMachine.initial, token, none, none))
      (.branch (fun state => (state.2.1.bind ProductMachine.leftLetter).isSome)
        (.push (.inr .reversedList)
          (fun state => (state.2.1.bind ProductMachine.leftLetter).getD .separator) (go (.inr .scanList)))
        (go (.inr .scanCounter)))
  | .inr .scanCounter => .pop (.inr .input)
      (fun _ token => (NatAddMachine.initial, none, none, token.bind ProductMachine.rightLetter))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr .temporary) (fun state => state.2.2.2.getD false) (go (.inr .scanCounter)))
        (go (.inr .restoreList)))
  | .inr .restoreList => .pop (.inr .reversedList)
      (fun _ head => (NatAddMachine.initial, none, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.push (.inr .queue) (fun state => state.2.2.1.getD .separator) (go (.inr .restoreList)))
        (go (.inr .restoreInitialCounter)))
  | .inr .restoreInitialCounter => .pop (.inr .temporary)
      (fun _ head => (NatAddMachine.initial, none, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inl .output) (fun state => state.2.2.2.getD false) (go (.inr .restoreInitialCounter)))
        (go (.inr .check)))
  | .inr .check => .peek (.inr .queue)
      (fun _ head => (NatAddMachine.initial, none, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.peek (.inl .output) (fun state head => (state.1, none, state.2.2.1, head))
          (.branch (fun state => state.2.2.2.isSome) (go (.inr .skip)) (go (.inr .collectFound))))
        (go (.inr .clearNone)))
  | .inr .skip => .pop (.inr .queue)
      (fun _ head => (NatAddMachine.initial, none, head, none))
      (.branch (fun state => FoldMachine.isData (state.2.2.1.getD .separator))
        (go (.inr .skip)) (go (.inr .prepareCounter)))
  | .inr .prepareCounter => .push (.inl .input) (fun _ => .bit true)
      (.push (.inl .input) (fun _ => .separator) (go (.inr .drainCounter)))
  | .inr .drainCounter => .pop (.inl .output)
      (fun _ head => (NatAddMachine.initial, none, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inr .temporary) (fun state => state.2.2.2.getD false) (go (.inr .drainCounter)))
        (go (.inr .restoreCounter)))
  | .inr .restoreCounter => .pop (.inr .temporary)
      (fun _ head => (NatAddMachine.initial, none, none, head))
      (.branch (fun state => state.2.2.2.isSome)
        (.push (.inl .input) (fun state => .bit (state.2.2.2.getD false)) (go (.inr .restoreCounter)))
        (go (.inl .collect)))
  | .inr .collectFound => .pop (.inr .queue)
      (fun _ head => (NatAddMachine.initial, none, head, none))
      (.branch (fun state => FoldMachine.isData (state.2.2.1.getD .separator))
        (.push (.inr .found) (fun state => state.2.2.1.getD .separator) (go (.inr .collectFound)))
        (go (.inr .cleanupSuffix)))
  | .inr .cleanupSuffix => .pop (.inr .queue)
      (fun _ head => (NatAddMachine.initial, none, head, none))
      (.branch (fun state => state.2.2.1.isSome) (go (.inr .cleanupSuffix)) (go (.inr .reverseFound)))
  | .inr .reverseFound => .pop (.inr .found)
      (fun _ head => (NatAddMachine.initial, none, head, none))
      (.branch (fun state => state.2.2.1.isSome)
        (.push (.inr .output) (fun state => foundLetter (state.2.2.1.getD .separator)) (go (.inr .reverseFound)))
        (.push (.inr .output) (fun _ => .success) (.load (fun _ => initial) .halt)))
  | .inr .clearNone => .pop (.inl .output)
      (fun _ head => (NatAddMachine.initial, none, none, head))
      (.branch (fun state => state.2.2.2.isSome) (go (.inr .clearNone))
        (.push (.inr .output) (fun _ => .failure) (.load (fun _ => initial) .halt)))

def computer : FinTM2 where
  K := Index
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := alphabet A
  Γk₀Fin := inferInstanceAs (Fintype (InputSymbol A))
  Λ := Label
  main := .inr .scanList
  σ := Control A
  initialState := initial
  m := program

def sourceData (input : List PairSymbol) (counter : Bits) : ∀ k, List (NatSubtractMachine.alphabet k)
  | .input => input
  | .temporary | .left | .sum => []
  | .output => counter

def joinedStacks (source : ∀ k, List (NatSubtractMachine.alphabet k)) (input : List (InputSymbol A))
    (reversedList queue found : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (FiniteFilterMachine.Symbol A)) : ∀ k, List (alphabet A k)
  | .inl k => source k
  | .inr .input => input
  | .inr .reversedList => reversedList
  | .inr .queue => queue
  | .inr .temporary => temporary
  | .inr .found => found
  | .inr .output => output

def cfg (label : Label) (sourceInput : List PairSymbol) (counter : Bits) (input : List (InputSymbol A))
    (reversedList queue found : List (FoldMachine.ListSymbol A)) (temporary : Bits)
    (output : List (FiniteFilterMachine.Symbol A)) : (computer (A := A)).Cfg where
  l := some label
  var := initial
  stk := joinedStacks (sourceData sourceInput counter) input reversedList queue found temporary output

theorem init_eq_cfg (input : List (InputSymbol A)) :
    initList (computer (A := A)) input = cfg (.inr .scanList) [] [] input [] [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k <;> rfl

end ImpDichotomy.Complexity.ListIndexMachine

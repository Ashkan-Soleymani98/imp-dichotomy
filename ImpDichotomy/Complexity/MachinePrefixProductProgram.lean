import ImpDichotomy.Complexity.MachineListParserBounds

namespace ImpDichotomy.Complexity.ProductParserMachine

open Turing Computability MachineComposition MachineEmbedding PrefixParserMachine

inductive WorkStack | first | second | temporary | output deriving DecidableEq, Fintype
inductive WorkLabel
  | firstInspect | firstValue | firstSuffix | restoreSecond
  | secondInspect | secondValue | secondSuffix | restoreSuffix | flushSecond | flushFirst | fail
  deriving DecidableEq, Fintype

abbrev Index (a b : FinTM2) := a.K ⊕ b.K ⊕ WorkStack
abbrev Label (a b : FinTM2) := a.Λ ⊕ b.Λ ⊕ WorkLabel
abbrev Control (a b : FinTM2) (A B : Type) :=
  a.σ × b.σ × Option (ResultSymbol A) × Option (ResultSymbol B) × Option Bool

def workAlphabet (A B : Type) : WorkStack → Type
  | .first => ResultSymbol A
  | .second => ResultSymbol B
  | .temporary => Bool
  | .output => ResultSymbol (ProductMachine.Symbol A B)

def alphabet (a b : FinTM2) (A B : Type) : Index a b → Type
  | .inl k => a.Γ k
  | .inr (.inl k) => b.Γ k
  | .inr (.inr k) => workAlphabet A B k

def initial (a b : FinTM2) {A B : Type} : Control a b A B :=
  (a.initialState, b.initialState, none, none, none)

def stacksFirst (a b : FinTM2) (A B : Type) : Stacks a.Γ (alphabet a b A B) where
  index := Sum.inl
  injective := Sum.inl_injective
  symbol _ := Equiv.refl _

def stacksSecond (a b : FinTM2) (A B : Type) : Stacks b.Γ (alphabet a b A B) where
  index k := .inr (.inl k)
  injective := Sum.inr_injective.comp Sum.inl_injective
  symbol _ := Equiv.refl _

def stateFirst (a b : FinTM2) (A B : Type) : State a.σ (Control a b A B) where
  embed s := (s, b.initialState, none, none, none)
  project := Prod.fst
  project_embed _ := rfl

def stateSecond (a b : FinTM2) (A B : Type) : State b.σ (Control a b A B) where
  embed s := (a.initialState, s, none, none, none)
  project state := state.2.1
  project_embed _ := rfl

def firstLetter {A B : Type} : Option (ResultSymbol A) → ResultSymbol (ProductMachine.Symbol A B)
  | some (.letter (.left x)) => .letter (.left (.left x))
  | _ => .failure

def secondLetter {A B : Type} : Option (ResultSymbol B) → ResultSymbol (ProductMachine.Symbol A B)
  | some (.letter (.left x)) => .letter (.left (.right x))
  | _ => .failure

variable {A B : Type} [Fintype A] [Fintype B]

def go (a b : FinTM2) (label : Label a b) : TM2.Stmt (alphabet a b A B) (Label a b) (Control a b A B) :=
  .load (fun _ => initial a b) (.goto (fun _ => label))

def program (a b : FinTM2) (_inputA : a.Γ a.k₀ ≃ Bool) (outputA : a.Γ a.k₁ ≃ ResultSymbol A)
    (inputB : b.Γ b.k₀ ≃ Bool) (outputB : b.Γ b.k₁ ≃ ResultSymbol B) :
    Label a b → TM2.Stmt (alphabet a b A B) (Label a b) (Control a b A B)
  | .inl label => FramedEmbedding.compile (stacksFirst a b A B) (stateFirst a b A B)
      Sum.inl (.inr (.inr .firstInspect)) (a.m label)
  | .inr (.inl label) => FramedEmbedding.compile (stacksSecond a b A B) (stateSecond a b A B)
      (fun x => .inr (.inl x)) (.inr (.inr .secondInspect)) (b.m label)
  | .inr (.inr .firstInspect) => .pop (.inl a.k₁)
      (fun _ head => (a.initialState, b.initialState, head.map outputA, none, none))
      (.branch (fun s => isSuccess s.2.2.1)
        (go a b (.inr (.inr .firstValue))) (go a b (.inr (.inr .fail))))
  | .inr (.inr .firstValue) => .pop (.inl a.k₁)
      (fun _ head => (a.initialState, b.initialState, head.map outputA, none, none))
      (.branch (fun s => isElement s.2.2.1)
        (.push (.inr (.inr .first)) (fun s => s.2.2.1.getD .failure)
          (go a b (.inr (.inr .firstValue))))
        (go a b (.inr (.inr .firstSuffix))))
  | .inr (.inr .firstSuffix) => .pop (.inl a.k₁)
      (fun _ head => (a.initialState, b.initialState, head.map outputA, none, none))
      (.branch (fun s => (suffixBit s.2.2.1).isSome)
        (.push (.inr (.inr .temporary)) (fun s => (suffixBit s.2.2.1).getD false)
          (go a b (.inr (.inr .firstSuffix))))
        (go a b (.inr (.inr .restoreSecond))))
  | .inr (.inr .restoreSecond) => .pop (.inr (.inr .temporary))
      (fun _ head => (a.initialState, b.initialState, none, none, head))
      (.branch (fun s => s.2.2.2.2.isSome)
        (.push (.inr (.inl b.k₀)) (fun s => inputB.symm (s.2.2.2.2.getD false))
          (go a b (.inr (.inr .restoreSecond))))
        (go a b (.inr (.inl b.main))))
  | .inr (.inr .secondInspect) => .pop (.inr (.inl b.k₁))
      (fun _ head => (a.initialState, b.initialState, none, head.map outputB, none))
      (.branch (fun s => isSuccess s.2.2.2.1)
        (go a b (.inr (.inr .secondValue))) (go a b (.inr (.inr .fail))))
  | .inr (.inr .secondValue) => .pop (.inr (.inl b.k₁))
      (fun _ head => (a.initialState, b.initialState, none, head.map outputB, none))
      (.branch (fun s => isElement s.2.2.2.1)
        (.push (.inr (.inr .second)) (fun s => s.2.2.2.1.getD .failure)
          (go a b (.inr (.inr .secondValue))))
        (go a b (.inr (.inr .secondSuffix))))
  | .inr (.inr .secondSuffix) => .pop (.inr (.inl b.k₁))
      (fun _ head => (a.initialState, b.initialState, none, head.map outputB, none))
      (.branch (fun s => (suffixBit s.2.2.2.1).isSome)
        (.push (.inr (.inr .temporary)) (fun s => (suffixBit s.2.2.2.1).getD false)
          (go a b (.inr (.inr .secondSuffix))))
        (go a b (.inr (.inr .restoreSuffix))))
  | .inr (.inr .restoreSuffix) => .pop (.inr (.inr .temporary))
      (fun _ head => (a.initialState, b.initialState, none, none, head))
      (.branch (fun s => s.2.2.2.2.isSome)
        (.push (.inr (.inr .output)) (fun s => .letter (.right (s.2.2.2.2.getD false)))
          (go a b (.inr (.inr .restoreSuffix))))
        (.push (.inr (.inr .output)) (fun _ => .letter .separator)
          (go a b (.inr (.inr .flushSecond)))))
  | .inr (.inr .flushSecond) => .pop (.inr (.inr .second))
      (fun _ head => (a.initialState, b.initialState, none, head, none))
      (.branch (fun s => s.2.2.2.1.isSome)
        (.push (.inr (.inr .output)) (fun s => secondLetter s.2.2.2.1)
          (go a b (.inr (.inr .flushSecond))))
        (.push (.inr (.inr .output)) (fun _ => .letter (.left .separator))
          (go a b (.inr (.inr .flushFirst)))))
  | .inr (.inr .flushFirst) => .pop (.inr (.inr .first))
      (fun _ head => (a.initialState, b.initialState, head, none, none))
      (.branch (fun s => s.2.2.1.isSome)
        (.push (.inr (.inr .output)) (fun s => firstLetter s.2.2.1)
          (go a b (.inr (.inr .flushFirst))))
        (.push (.inr (.inr .output)) (fun _ => .success) (.load (fun _ => initial a b) .halt)))
  | .inr (.inr .fail) => .pop (.inr (.inr .first))
      (fun _ head => (a.initialState, b.initialState, head, none, none))
      (.branch (fun s => s.2.2.1.isSome) (go a b (.inr (.inr .fail)))
        (.push (.inr (.inr .output)) (fun _ => .failure) (.load (fun _ => initial a b) .halt)))

def computer (a b : FinTM2) (inputA : a.Γ a.k₀ ≃ Bool) (outputA : a.Γ a.k₁ ≃ ResultSymbol A)
    (inputB : b.Γ b.k₀ ≃ Bool) (outputB : b.Γ b.k₁ ≃ ResultSymbol B) : FinTM2 := by
  letI := a.kFin
  letI := b.kFin
  letI := a.ΛFin
  letI := b.ΛFin
  letI := a.σFin
  letI := b.σFin
  exact {
    K := Index a b
    k₀ := .inl a.k₀
    k₁ := .inr (.inr .output)
    Γ := alphabet a b A B
    Γk₀Fin := a.Γk₀Fin
    Λ := Label a b
    main := .inl a.main
    σ := Control a b A B
    initialState := initial a b
    m := program a b inputA outputA inputB outputB
  }

def joinedStacks (a b : FinTM2) (sa : ∀ k, List (a.Γ k)) (sb : ∀ k, List (b.Γ k))
    (first : List (ResultSymbol A)) (second : List (ResultSymbol B)) (temporary : Bits)
    (output : List (ResultSymbol (ProductMachine.Symbol A B))) : ∀ k, List (alphabet a b A B k)
  | .inl k => sa k
  | .inr (.inl k) => sb k
  | .inr (.inr .first) => first
  | .inr (.inr .second) => second
  | .inr (.inr .temporary) => temporary
  | .inr (.inr .output) => output

variable (a b : FinTM2) (inputA : a.Γ a.k₀ ≃ Bool) (outputA : a.Γ a.k₁ ≃ ResultSymbol A)
variable (inputB : b.Γ b.k₀ ≃ Bool) (outputB : b.Γ b.k₁ ≃ ResultSymbol B)

def cfg (label : Label a b) (sa : ∀ k, List (a.Γ k)) (sb : ∀ k, List (b.Γ k))
    (first : List (ResultSymbol A)) (second : List (ResultSymbol B)) (temporary : Bits)
    (output : List (ResultSymbol (ProductMachine.Symbol A B))) :
    (computer a b inputA outputA inputB outputB).Cfg where
  l := some label
  var := initial a b
  stk := joinedStacks a b sa sb first second temporary output

def emptyCfg (label : WorkLabel) (first : List (ResultSymbol A)) (second : List (ResultSymbol B))
    (temporary : Bits) (output : List (ResultSymbol (ProductMachine.Symbol A B))) :=
  cfg a b inputA outputA inputB outputB (.inr (.inr label)) (fun _ => []) (fun _ => []) first second temporary output

def firstInputCfg (input : Bits) :=
  cfg a b inputA outputA inputB outputB (.inl a.main)
    (ListParserMachine.inputStacks a (input.map inputA.symm)) (fun _ => []) [] [] [] []

def firstOutputCfg (label : WorkLabel) (word : List (ResultSymbol A))
    (first : List (ResultSymbol A)) (temporary : Bits) :=
  cfg a b inputA outputA inputB outputB (.inr (.inr label))
    (ListParserMachine.outputStacks a (word.map outputA.symm)) (fun _ => []) first [] temporary []

def secondInputCfg (label : Label a b) (input : Bits) (first : List (ResultSymbol A)) (temporary : Bits) :=
  cfg a b inputA outputA inputB outputB label (fun _ => [])
    (ListParserMachine.inputStacks b (input.map inputB.symm)) first [] temporary []

def secondOutputCfg (label : WorkLabel) (word : List (ResultSymbol B))
    (first : List (ResultSymbol A)) (second : List (ResultSymbol B)) (temporary : Bits) :=
  cfg a b inputA outputA inputB outputB (.inr (.inr label)) (fun _ => [])
    (ListParserMachine.outputStacks b (word.map outputB.symm)) first second temporary []

end ImpDichotomy.Complexity.ProductParserMachine

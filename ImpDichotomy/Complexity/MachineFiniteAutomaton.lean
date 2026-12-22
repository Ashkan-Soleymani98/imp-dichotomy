import ImpDichotomy.Complexity.MachineList

/-!
# Actual finite automata with a finite-valued result

The automaton state is genuinely finite and independent of input length.
Its scan compiles to a two-stack TM2 machine that consumes the input and
emits one result symbol, resets its state and halts in `n+1` steps.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

def singletonEncoding (A : Type) [Fintype A] : FinEncoding A where
  Γ := A
  encode a := [a]
  decode
    | [a] => some a
    | _ => none
  decode_encode _ := rfl
  ΓFin := inferInstance

structure FiniteAutomaton (A B S : Type) where
  start : S
  step : S → A → S
  finish : S → B

def FiniteAutomaton.run {A B S : Type} (M : FiniteAutomaton A B S) (input : List A) : B :=
  M.finish (input.foldl M.step M.start)

namespace FiniteAutomatonMachine

inductive Stack
  | input
  | output
  deriving DecidableEq, Fintype

inductive Label
  | scan
  deriving DecidableEq, Fintype

def alphabet (A B : Type) : Stack → Type
  | .input => A
  | .output => B

variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]

def initial (M : FiniteAutomaton A B S) : S × Option A := (M.start, none)

def advance (M : FiniteAutomaton A B S) (state : S × Option A) : S :=
  state.2.elim state.1 (M.step state.1)

def computer (M : FiniteAutomaton A B S) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet A B
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Label
  main := .scan
  σ := S × Option A
  initialState := initial M
  m _ := .pop .input (fun state head => (state.1, head))
    (.branch (fun state => state.2.isSome)
      (.load (fun state => (advance M state, none)) (.goto (fun _ => .scan)))
      (.push .output (fun state => M.finish state.1)
        (.load (fun _ => initial M) .halt)))

def cfg (M : FiniteAutomaton A B S) (state : S) (input : List A) (output : List B) :
    (computer M).Cfg where
  l := some .scan
  var := (state, none)
  stk
    | .input => input
    | .output => output

theorem init_eq_cfg (M : FiniteAutomaton A B S) (input : List A) :
    initList (computer M) input = cfg M M.start input [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step (M : FiniteAutomaton A B S) (state : S) (a : A)
    (input : List A) (output : List B) :
    (computer M).step (cfg M state (a :: input) output) =
      some (cfg M (M.step state a) input output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_nil_step (M : FiniteAutomaton A B S) (state : S) (output : List B) :
    (computer M).step (cfg M state [] output) =
      some (haltList (computer M) (M.finish state :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def scan_run (M : FiniteAutomaton A B S) (state : S) (input : List A) (output : List B) :
    EvalsToInTime (computer M).step (cfg M state input output)
      (some (haltList (computer M) (M.finish (input.foldl M.step state) :: output)))
      (input.length + 1) := by
  induction input generalizing state with
  | nil => exact {
      steps := 1
      evals_in_steps := scan_nil_step M state output
      steps_le_m := le_rfl
    }
  | cons a input ih =>
    let htail := ih (M.step state a)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa only [List.length_cons] using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        scan_cons_step, List.foldl_cons] using htail.evals_in_steps

def computer_outputs (M : FiniteAutomaton A B S) (input : List A) :
    TM2OutputsInTime (computer M) input (some [M.run input]) (input.length + 1) := by
  have h := scan_run M M.start input []
  rw [← init_eq_cfg] at h
  exact ⟨h.toEvalsTo, h.steps_le_m⟩

noncomputable def computableInPolyTime (M : FiniteAutomaton A B S) :
    TM2ComputableInPolyTime (listEncoding A) (singletonEncoding B) M.run where
  tm := computer M
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun input := by
    change TM2OutputsInTime (computer M) (input.map id)
      (some ([M.run input].map id)) ((Polynomial.X + 1 : Polynomial ℕ).eval input.length)
    simpa using computer_outputs M input

end FiniteAutomatonMachine

end ImpDichotomy.Complexity

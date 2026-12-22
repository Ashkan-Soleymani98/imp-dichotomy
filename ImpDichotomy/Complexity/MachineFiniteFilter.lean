import ImpDichotomy.Complexity.MachineList

/-!
# Compiling finite-state string filters to actual TM2 programs

Each input symbol updates a finite state and emits at most one output symbol.
The final state accepts or rejects the whole word. Rejection discards every
provisional output. The compiled three-stack machine has a uniform `2*n+2`
step bound and empties its input and work stacks, even on rejection.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

structure FiniteFilter (A B S : Type) where
  start : S
  step : S → A → S × Option B
  accept : S → Bool

namespace FiniteFilter

variable {A B S : Type}

def scan (T : FiniteFilter A B S) : S → List A → S × List (Option B)
  | state, [] => (state, [])
  | state, a :: rest =>
    let next := T.step state a
    let tail := T.scan next.1 rest
    (tail.1, next.2 :: tail.2)

@[simp]
theorem scan_length (T : FiniteFilter A B S) (state : S) (input : List A) :
    (T.scan state input).2.length = input.length := by
  induction input generalizing state with
  | nil => rfl
  | cons a input ih =>
    simpa only [scan, List.length_cons] using congrArg Nat.succ (ih (T.step state a).1)

def run (T : FiniteFilter A B S) (input : List A) : Option (List B) :=
  let result := T.scan T.start input
  if T.accept result.1 then some (result.2.filterMap id) else none

theorem run_length_le (T : FiniteFilter A B S) (input : List A) (output : List B)
    (h : T.run input = some output) : output.length ≤ input.length := by
  dsimp only [run] at h
  split_ifs at h
  · have he : (T.scan T.start input).2.filterMap id = output := Option.some.inj h
    rw [← he, ← T.scan_length T.start input]
    exact List.length_filterMap_le _ _

end FiniteFilter

namespace FiniteFilterMachine

inductive Symbol (B : Type)
  | failure
  | success
  | letter : B → Symbol B
  deriving DecidableEq, Fintype

def encode {B : Type} : Option (List B) → List (Symbol B)
  | none => [.failure]
  | some word => .success :: word.map .letter

def decodeLetters {B : Type} : List (Symbol B) → Option (List B)
  | [] => some []
  | .letter b :: rest => List.cons b <$> decodeLetters rest
  | _ => none

def decode {B : Type} : List (Symbol B) → Option (Option (List B))
  | [.failure] => some none
  | .success :: rest => some <$> decodeLetters rest
  | _ => none

@[simp]
theorem decodeLetters_map {B : Type} (word : List B) :
    decodeLetters (word.map Symbol.letter) = some word := by
  induction word with
  | nil => rfl
  | cons b word ih => simp [decodeLetters, ih]

@[simp]
theorem decode_encode {B : Type} (result : Option (List B)) : decode (encode result) = some result := by
  cases result <;> simp [decode, encode]

def outputEncoding (B : Type) [Fintype B] : FinEncoding (Option (List B)) where
  Γ := Symbol B
  encode := encode
  decode := decode
  decode_encode := decode_encode
  ΓFin := inferInstance

inductive Stack
  | input
  | temporary
  | output
  deriving DecidableEq, Fintype

inductive Label
  | scan
  | flush
  | discard
  deriving DecidableEq, Fintype

def alphabet (A B : Type) : Stack → Type
  | .input => A
  | .temporary => Option B
  | .output => Symbol B

variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]

abbrev State (A B S : Type) := S × Option A × Option (Option B)

def readStep (T : FiniteFilter A B S) (state : State A B S) : S × Option B :=
  state.2.1.elim (state.1, none) (T.step state.1)

def initial (T : FiniteFilter A B S) : State A B S := (T.start, none, none)

def finishLabel (T : FiniteFilter A B S) (state : S) : Label :=
  if T.accept state then .flush else .discard

def computer (T : FiniteFilter A B S) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet A B
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Label
  main := .scan
  σ := State A B S
  initialState := initial T
  m
    | .scan => .pop .input (fun state head => (state.1, head, none))
        (.branch (fun state => state.2.1.isSome)
          (.push .temporary (fun state => (readStep T state).2)
            (.load (fun state => ((readStep T state).1, none, none))
              (.goto (fun _ => .scan))))
          (.branch (fun state => T.accept state.1)
            (.load (fun _ => initial T) (.goto (fun _ => .flush)))
            (.load (fun _ => initial T) (.goto (fun _ => .discard)))))
    | .flush => .pop .temporary (fun _ head => (T.start, none, head))
        (.branch (fun state => state.2.2.isSome)
          (.branch (fun state => (state.2.2.getD none).isSome)
            (.push .output (fun state => (state.2.2.getD none).elim .failure Symbol.letter)
              (.load (fun _ => initial T) (.goto (fun _ => .flush))))
            (.load (fun _ => initial T) (.goto (fun _ => .flush))))
          (.push .output (fun _ => .success) (.load (fun _ => initial T) .halt)))
    | .discard => .pop .temporary (fun _ head => (T.start, none, head))
        (.branch (fun state => state.2.2.isSome)
          (.load (fun _ => initial T) (.goto (fun _ => .discard)))
          (.push .output (fun _ => .failure) (.load (fun _ => initial T) .halt)))

def cfg (T : FiniteFilter A B S) (label : Label) (state : S)
    (input : List A) (temporary : List (Option B)) (output : List (Symbol B)) :
    (computer T).Cfg where
  l := some label
  var := (state, none, none)
  stk
    | .input => input
    | .temporary => temporary
    | .output => output

theorem init_eq_cfg (T : FiniteFilter A B S) (input : List A) :
    initList (computer T) input = cfg T .scan T.start input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step (T : FiniteFilter A B S) (state : S) (a : A)
    (input : List A) (temporary : List (Option B)) (output : List (Symbol B)) :
    (computer T).step (cfg T .scan state (a :: input) temporary output) =
      some (cfg T .scan (T.step state a).1 input ((T.step state a).2 :: temporary) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_nil_step (T : FiniteFilter A B S) (state : S)
    (temporary : List (Option B)) (output : List (Symbol B)) :
    (computer T).step (cfg T .scan state [] temporary output) =
      some (cfg T (finishLabel T state) T.start [] temporary output) := by
  have he : (computer T).step (cfg T .scan state [] temporary output) =
      if T.accept state then some (cfg T .flush T.start [] temporary output)
      else some (cfg T .discard T.start [] temporary output) := by
    cases h : T.accept state <;>
      simp [FinTM2.step, TM2.step, TM2.stepAux, computer, cfg, initial, h]
  rw [he]
  cases h : T.accept state <;> simp [finishLabel, h]

theorem flush_none_step (T : FiniteFilter A B S)
    (temporary : List (Option B)) (output : List (Symbol B)) :
    (computer T).step (cfg T .flush T.start [] (none :: temporary) output) =
      some (cfg T .flush T.start [] temporary output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flush_some_step (T : FiniteFilter A B S) (b : B)
    (temporary : List (Option B)) (output : List (Symbol B)) :
    (computer T).step (cfg T .flush T.start [] (some b :: temporary) output) =
      some (cfg T .flush T.start [] temporary (Symbol.letter b :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flush_nil_step (T : FiniteFilter A B S) (output : List (Symbol B)) :
    (computer T).step (cfg T .flush T.start [] [] output) =
      some (haltList (computer T) (Symbol.success :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem discard_cons_step (T : FiniteFilter A B S) (b : Option B)
    (temporary : List (Option B)) (output : List (Symbol B)) :
    (computer T).step (cfg T .discard T.start [] (b :: temporary) output) =
      some (cfg T .discard T.start [] temporary output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem discard_nil_step (T : FiniteFilter A B S) (output : List (Symbol B)) :
    (computer T).step (cfg T .discard T.start [] [] output) =
      some (haltList (computer T) (Symbol.failure :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def scan_run (T : FiniteFilter A B S) (state : S) (input : List A)
    (temporary : List (Option B)) (output : List (Symbol B)) :
    EvalsToInTime (computer T).step (cfg T .scan state input temporary output)
      (some (cfg T (finishLabel T (T.scan state input).1) T.start []
        ((T.scan state input).2.reverse ++ temporary) output)) (input.length + 1) := by
  induction input generalizing state temporary with
  | nil => exact ⟨⟨1, scan_nil_step T state temporary output⟩, le_refl _⟩
  | cons a input ih =>
    let htail := ih (T.step state a).1 ((T.step state a).2 :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, scan_cons_step,
      FiniteFilter.scan, List.reverse_cons, List.append_assoc, List.singleton_append] using
        htail.evals_in_steps

def flush_run (T : FiniteFilter A B S) (temporary : List (Option B)) (output : List (Symbol B)) :
    EvalsToInTime (computer T).step (cfg T .flush T.start [] temporary output)
      (some (haltList (computer T)
        (.success :: ((temporary.filterMap id).reverse.map Symbol.letter ++ output))))
      (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, flush_nil_step T output⟩, le_refl _⟩
  | cons b temporary ih =>
    cases b with
    | none =>
      let htail := ih output
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, flush_none_step,
        List.filterMap_cons, id_eq, Option.map_none] using htail.evals_in_steps
    | some b =>
      let htail := ih (Symbol.letter b :: output)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, flush_some_step,
        List.filterMap_cons, id_eq, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps

def discard_run (T : FiniteFilter A B S) (temporary : List (Option B))
    (output : List (Symbol B)) :
    EvalsToInTime (computer T).step (cfg T .discard T.start [] temporary output)
      (some (haltList (computer T) (.failure :: output))) (temporary.length + 1) := by
  induction temporary with
  | nil => exact ⟨⟨1, discard_nil_step T output⟩, le_refl _⟩
  | cons b temporary ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, discard_cons_step] using
      ih.evals_in_steps

def finish_run (T : FiniteFilter A B S) (state : S) (temporary : List (Option B)) :
    EvalsToInTime (computer T).step (cfg T (finishLabel T state) T.start [] temporary [])
      (some (haltList (computer T) (encode
        (if T.accept state then some ((temporary.filterMap id).reverse) else none))))
      (temporary.length + 1) := by
  cases h : T.accept state with
  | false => simpa only [finishLabel, h, Bool.false_eq_true, ↓reduceIte, encode] using
      discard_run T temporary []
  | true => simpa only [finishLabel, h, ↓reduceIte, encode, List.append_nil] using
      flush_run T temporary []

def computer_outputs (T : FiniteFilter A B S) (input : List A) :
    TM2OutputsInTime (computer T) input (some (encode (T.run input))) (2 * input.length + 2) := by
  have hs : EvalsToInTime (computer T).step (initList (computer T) input)
      (some (cfg T (finishLabel T (T.scan T.start input).1) T.start []
        (T.scan T.start input).2.reverse [])) (input.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using scan_run T T.start input [] []
  have hf : EvalsToInTime (computer T).step
      (cfg T (finishLabel T (T.scan T.start input).1) T.start []
        (T.scan T.start input).2.reverse [])
      (some (haltList (computer T) (encode (T.run input)))) (input.length + 1) := by
    simpa only [List.filterMap_reverse, List.reverse_reverse, List.length_reverse,
      T.scan_length, FiniteFilter.run] using finish_run T (T.scan T.start input).1
        (T.scan T.start input).2.reverse
  let h := EvalsToInTime.trans (computer T).step _ _ _ _ _ hs hf
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  omega

noncomputable def computableInPolyTime (T : FiniteFilter A B S) :
    TM2ComputableInPolyTime (listEncoding A) (outputEncoding B) T.run where
  tm := computer T
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    change TM2OutputsInTime (computer T) (input.map id) (some ((encode (T.run input)).map id))
      ((2 * Polynomial.X + 2).eval input.length)
    simpa using computer_outputs T input

end FiniteFilterMachine

end ImpDichotomy.Complexity

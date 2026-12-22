import ImpDichotomy.Complexity.MachineFiniteAutomaton

/-!
# Expanding a finite result symbol into its fixed finite-alphabet word

Output alphabets are finite and carry a fixed default letter used only to totalize control functions. Only tails of the finitely many fixed output words occur in control; their
explicit finite catalogue supplies its Fintype instance. Arbitrary input
words or unbounded integers are never stored in control. A real three-stack
machine emits the selected word, resets control and empties its work stack.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace FiniteWordMachine

variable {A : Type}

def catalogue {B : Type} (f : A → List B) (alphabet : List A) : List (List B) :=
  [] :: alphabet.flatMap (fun a => (f a).tails)

abbrev Word {B : Type} (f : A → List B) (alphabet : List A) := {word : List B // word ∈ catalogue f alphabet}

instance wordFintype {B : Type} [DecidableEq B] (f : A → List B) (alphabet : List A) : Fintype (Word f alphabet) :=
  Fintype.ofFinset (catalogue f alphabet).toFinset (fun _ => List.mem_toFinset)

def emptyWord {B : Type} (f : A → List B) (alphabet : List A) : Word f alphabet :=
  ⟨[], List.mem_cons_self⟩

theorem tail_mem_catalogue {B : Type} (f : A → List B) (alphabet : List A) (word : List B)
    (hword : word ∈ catalogue f alphabet) : word.tail ∈ catalogue f alphabet := by
  rcases List.mem_cons.mp hword with rfl | hmem
  · exact List.mem_cons_self
  · obtain ⟨a, ha, hsuffix⟩ := List.mem_flatMap.mp hmem
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨a, ha, (List.mem_tails _ _).mpr ?_⟩
    exact (List.tail_suffix word).trans ((List.mem_tails _ _).mp hsuffix)

def tailWord {B : Type} {f : A → List B} {alphabet : List A} (word : Word f alphabet) : Word f alphabet :=
  ⟨word.val.tail, tail_mem_catalogue f alphabet word.val word.property⟩

def selectedWord {B : Type} (f : A → List B) (alphabet : List A) (complete : ∀ a, a ∈ alphabet) :
    Option A → Word f alphabet
  | none => emptyWord f alphabet
  | some a => ⟨f a, List.mem_cons_of_mem [] (List.mem_flatMap.mpr
      ⟨a, complete a, (List.mem_tails _ _).mpr (List.suffix_refl _)⟩)⟩

def outputBound {B : Type} (f : A → List B) (alphabet : List A) : ℕ := (alphabet.map (fun a => (f a).length)).sum

theorem outputLength_le_bound {B : Type} (f : A → List B) (alphabet : List A) (a : A) (ha : a ∈ alphabet) :
    (f a).length ≤ outputBound f alphabet := by
  induction alphabet with
  | nil => simp only [List.not_mem_nil] at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | htail
    · simp only [outputBound, List.map_cons, List.sum_cons]; omega
    · have h := ih htail
      unfold outputBound at h
      simp only [outputBound, List.map_cons, List.sum_cons]
      omega

variable {G : Type} [Fintype G] [DecidableEq G] [Inhabited G]

inductive Stack
  | input
  | temporary
  | output
  deriving DecidableEq, Fintype

inductive Label
  | read
  | emit
  | flush
  deriving DecidableEq, Fintype

def alphabetType (A : Type) : Stack → Type
  | .input => A
  | .temporary | .output => G

def initial (f : A → List G) (alphabet : List A) : Word f alphabet × Option G :=
  (emptyWord f alphabet, none)

def computer [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabetType (G := G) A
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Label
  main := .read
  σ := Word f alphabet × Option G
  initialState := initial f alphabet
  m
    | .read => .pop .input (fun _ head => (selectedWord f alphabet complete head, none))
        (.goto (fun _ => .emit))
    | .emit => .branch (fun state => state.1.val.isEmpty)
        (.load (fun _ => initial f alphabet) (.goto (fun _ => .flush)))
        (.push .temporary (fun state => state.1.val.headD default)
          (.load (fun state => (tailWord state.1, none)) (.goto (fun _ => .emit))))
    | .flush => .pop .temporary (fun _ head => (emptyWord f alphabet, head))
        (.branch (fun state => state.2.isSome)
          (.push .output (fun state => state.2.getD default)
            (.load (fun _ => initial f alphabet) (.goto (fun _ => .flush))))
          (.load (fun _ => initial f alphabet) .halt))

def cfg [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (label : Label) (word : Word f alphabet) (temporary output : List G) :
    (computer f alphabet complete).Cfg where
  l := some label
  var := (word, none)
  stk
    | .input => []
    | .temporary => temporary
    | .output => output

theorem read_step [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet) (a : A) :
    (computer f alphabet complete).step (initList (computer f alphabet complete) [a]) =
      some (cfg f alphabet complete .emit (selectedWord f alphabet complete (some a)) [] []) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem emit_nil_step [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (h : [] ∈ catalogue f alphabet) (temporary output : List G) :
    (computer f alphabet complete).step (cfg f alphabet complete .emit ⟨[], h⟩ temporary output) =
      some (cfg f alphabet complete .flush (emptyWord f alphabet) temporary output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem emit_cons_step [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (b : G) (word : List G) (h : b :: word ∈ catalogue f alphabet) (temporary output : List G) :
    (computer f alphabet complete).step (cfg f alphabet complete .emit ⟨b :: word, h⟩ temporary output) =
      some (cfg f alphabet complete .emit (tailWord ⟨b :: word, h⟩) (b :: temporary) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flush_cons_step [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (b : G) (temporary output : List G) :
    (computer f alphabet complete).step
      (cfg f alphabet complete .flush (emptyWord f alphabet) (b :: temporary) output) =
      some (cfg f alphabet complete .flush (emptyWord f alphabet) temporary (b :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem flush_nil_step [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (output : List G) :
    (computer f alphabet complete).step (cfg f alphabet complete .flush (emptyWord f alphabet) [] output) =
      some (haltList (computer f alphabet complete) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def emit_run [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet) :
    ∀ (word : List G) (h : word ∈ catalogue f alphabet) (temporary output : List G),
      EvalsToInTime (computer f alphabet complete).step
        (cfg f alphabet complete .emit ⟨word, h⟩ temporary output)
        (some (cfg f alphabet complete .flush (emptyWord f alphabet) (word.reverse ++ temporary) output))
        (word.length + 1) := by
  intro word
  induction word with
  | nil =>
    intro h temporary output
    exact { steps := 1, evals_in_steps := emit_nil_step f alphabet complete h temporary output, steps_le_m := le_rfl }
  | cons b word ih =>
    intro h temporary output
    let htail := ih (tail_mem_catalogue f alphabet (b :: word) h) (b :: temporary) output
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa only [List.length_cons] using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, emit_cons_step,
      List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def flush_run [Fintype A] (f : A → List G) (alphabet : List A) (complete : ∀ a, a ∈ alphabet)
    (temporary output : List G) :
    EvalsToInTime (computer f alphabet complete).step
      (cfg f alphabet complete .flush (emptyWord f alphabet) temporary output)
      (some (haltList (computer f alphabet complete) (temporary.reverse ++ output))) (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact { steps := 1, evals_in_steps := flush_nil_step f alphabet complete output, steps_le_m := le_rfl }
  | cons b temporary ih =>
    let htail := ih (b :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa only [List.length_cons] using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, flush_cons_step,
      List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def computer_outputs [Fintype A] (f : A → List G) (alphabet : List A)
    (complete : ∀ a, a ∈ alphabet) (a : A) :
    TM2OutputsInTime (computer f alphabet complete) [a] (some (f a))
      (2 * (f a).length + 3) := by
  let start := initList (computer f alphabet complete) [a]
  let emitted := cfg f alphabet complete .emit (selectedWord f alphabet complete (some a)) [] []
  let flushing := cfg f alphabet complete .flush (emptyWord f alphabet) (f a).reverse []
  let done := haltList (computer f alphabet complete) (f a)
  have hread : EvalsToInTime (computer f alphabet complete).step start (some emitted) 1 :=
    { steps := 1, evals_in_steps := read_step f alphabet complete a, steps_le_m := le_rfl }
  have hemit : EvalsToInTime (computer f alphabet complete).step emitted (some flushing)
      ((f a).length + 1) := by
    simpa [emitted, flushing, selectedWord] using
      emit_run f alphabet complete (f a) (selectedWord f alphabet complete (some a)).property [] []
  have hflush : EvalsToInTime (computer f alphabet complete).step flushing (some done)
      ((f a).length + 1) := by
    simpa [flushing, done] using flush_run f alphabet complete (f a).reverse []
  have h := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ hread hemit) hflush
  exact ⟨h.toEvalsTo, by have ht := h.steps_le_m; omega⟩

noncomputable def computableInPolyTime [Fintype A] (f : A → List G) (alphabet : List A)
    (complete : ∀ a, a ∈ alphabet) :
    TM2ComputableInPolyTime (singletonEncoding A) (listEncoding G) f where
  tm := computer f alphabet complete
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C (2 * outputBound f alphabet + 3)
  outputsFun a := by
    change TM2OutputsInTime (computer f alphabet complete) ([a].map id)
      (some ((f a).map id)) ((Polynomial.C (2 * outputBound f alphabet + 3) : Polynomial ℕ).eval 1)
    have h := computer_outputs f alphabet complete a
    have h' : TM2OutputsInTime (computer f alphabet complete) [a] (some (f a))
        (2 * outputBound f alphabet + 3) := by
      refine ⟨h.1, ?_⟩
      have hb := outputLength_le_bound f alphabet a (complete a)
      have ht := h.2
      omega
    simpa using h'

end FiniteWordMachine

end ImpDichotomy.Complexity

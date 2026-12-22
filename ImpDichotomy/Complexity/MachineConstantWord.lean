import ImpDichotomy.Complexity.MachineFold

/-!
# Input-consuming constant-word machines

A fixed word is part of the finite program. Every input symbol is consumed;
the final finite statement writes the word and resets control. Empty input
and output alphabets and the empty output word are allowed.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace ConstantWordMachine

def pushStack {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (word : List (Γ k))
    (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  match word with
  | [] => q
  | b :: rest => pushStack k rest (.push k (fun _ => b) q)

theorem pushStack_stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (word : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (state : σ)
    (tape : ∀ j, List (Γ j)) :
    TM2.stepAux (pushStack k word q) state tape =
      TM2.stepAux q state (Function.update tape k (word ++ tape k)) := by
  induction word generalizing q tape with
  | nil => simp [pushStack]
  | cons b rest ih =>
    rw [pushStack, ih]
    change TM2.stepAux q state (Function.update (Function.update tape k (rest ++ tape k)) k
      (b :: (Function.update tape k (rest ++ tape k)) k)) = _
    simp only [Function.update_self, Function.update_idem, List.cons_append]

abbrev Stack := EmptyOutputMachine.Stack
abbrev alphabet := EmptyOutputMachine.alphabet

def pushWord {A B : Type} (word : List B)
    (q : TM2.Stmt (alphabet A B) Unit (Option A)) : TM2.Stmt (alphabet A B) Unit (Option A) :=
  match word with
  | [] => q
  | b :: rest => pushWord rest (.push .output (fun _ => b) q)

theorem pushWord_stepAux {A B : Type} (word : List B)
    (q : TM2.Stmt (alphabet A B) Unit (Option A)) (state : Option A)
    (tape : ∀ k, List (alphabet A B k)) :
    TM2.stepAux (pushWord word q) state tape =
      TM2.stepAux q state (Function.update tape EmptyOutputMachine.Stack.output (word ++ (show List B from tape EmptyOutputMachine.Stack.output))) := by
  induction word generalizing q tape with
  | nil => simp [pushWord]
  | cons b rest ih =>
    rw [pushWord, ih]
    change TM2.stepAux q state (Function.update
      (Function.update tape EmptyOutputMachine.Stack.output (rest ++ (show List B from tape EmptyOutputMachine.Stack.output))) EmptyOutputMachine.Stack.output
      (b :: (Function.update tape EmptyOutputMachine.Stack.output (rest ++ (show List B from tape EmptyOutputMachine.Stack.output))) EmptyOutputMachine.Stack.output)) = _
    simp only [Function.update_self, Function.update_idem, List.cons_append]

def computer (A : Type) [Fintype A] {B : Type} (word : List B) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet A B
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Unit
  main := ()
  σ := Option A
  initialState := none
  m _ := .pop .input (fun _ head => head)
    (.branch Option.isSome
      (.load (fun _ => none) (.goto (fun _ => ())))
      (pushWord word (.load (fun _ => none) .halt)))

def cfg {A B : Type} [Fintype A] (word : List B) (input : List A) : (computer A word).Cfg where
  l := some ()
  var := none
  stk | .input => input | .output => []

theorem init_eq_cfg {A B : Type} [Fintype A] (word : List B) (input : List A) :
    initList (computer A word) input = cfg word input := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem cons_step {A B : Type} [Fintype A] (word : List B) (a : A) (input : List A) :
    (computer A word).step (cfg word (a :: input)) = some (cfg word input) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem nil_step {A B : Type} [Fintype A] (word : List B) :
    (computer A word).step (cfg word []) = some (haltList (computer A word) word) := by
  change some (TM2.stepAux (pushWord word (.load (fun _ => none) .halt)) none
    (Function.update (cfg (A := A) word []).stk EmptyOutputMachine.Stack.input [])) = _
  rw [pushWord_stepAux]
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> simp [cfg, haltList, computer]

def outputs {A B : Type} [Fintype A] (word : List B) (input : List A) :
    TM2OutputsInTime (computer A word) input (some word) (input.length + 1) := by
  induction input with
  | nil => exact ⟨⟨1, by simpa only [init_eq_cfg] using (nil_step (A := A) word)⟩, le_rfl⟩
  | cons a input ih =>
    refine { steps := ih.steps + 1, evals_in_steps := ?_, steps_le_m := ?_ }
    · simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        init_eq_cfg, cons_step] using ih.evals_in_steps
    · simpa only [List.length_cons] using Nat.add_le_add_right ih.steps_le_m 1

end ConstantWordMachine

noncomputable def constantEncodedComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (b : B) :
    TM2ComputableInPolyTime ea eb (fun _ => b) := by
  letI := ea.ΓFin
  exact {
    tm := ConstantWordMachine.computer ea.Γ (eb.encode b)
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun a := by
      change TM2OutputsInTime (ConstantWordMachine.computer ea.Γ (eb.encode b))
        ((ea.encode a).map id) (some ((eb.encode b).map id))
        ((Polynomial.X + 1 : Polynomial ℕ).eval (ea.encode a).length)
      simpa using ConstantWordMachine.outputs (eb.encode b) (ea.encode a)
  }

end ImpDichotomy.Complexity

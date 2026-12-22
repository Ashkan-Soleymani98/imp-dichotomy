import ImpDichotomy.Complexity.MachineList

/-!
# Delimited finite product encodings and projection machines

Letters identify their coordinate and a distinct separator keeps field
boundaries explicit, including empty coordinate words. Coordinate projection
is performed by a concrete finite filter-and-reverse TM2 program.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace ProductMachine

inductive Symbol (A B : Type)
  | left : A → Symbol A B
  | separator
  | right : B → Symbol A B
  deriving DecidableEq, Fintype

instance {A B : Type} : Inhabited (Symbol A B) := ⟨.separator⟩

def leftLetter {A B : Type} : Symbol A B → Option A
  | .left a => some a
  | _ => none

def rightLetter {A B : Type} : Symbol A B → Option B
  | .right b => some b
  | _ => none

def encode {A B : Type} (left : List A) (right : List B) : List (Symbol A B) :=
  left.map .left ++ .separator :: right.map .right

@[simp] theorem left_encode {A B : Type} (left : List A) (right : List B) :
    (encode left right).filterMap leftLetter = left := by
  simp [encode, List.filterMap_append, List.filterMap_map, Function.comp_def, leftLetter]

@[simp] theorem right_encode {A B : Type} (left : List A) (right : List B) :
    (encode left right).filterMap rightLetter = right := by
  simp [encode, List.filterMap_append, List.filterMap_map, Function.comp_def, rightLetter]

@[simp] theorem encode_length {A B : Type} (left : List A) (right : List B) :
    (encode left right).length = left.length + right.length + 1 := by simp [encode]; omega

def encoding {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B) : FinEncoding (A × B) where
  Γ := Symbol ea.Γ eb.Γ
  encode pair := encode (ea.encode pair.1) (eb.encode pair.2)
  decode word := do
    let a ← ea.decode (word.filterMap leftLetter)
    let b ← eb.decode (word.filterMap rightLetter)
    pure (a, b)
  decode_encode pair := by simp [ea.decode_encode, eb.decode_encode]
  ΓFin := by letI := ea.ΓFin; letI := eb.ΓFin; infer_instance

@[simp] theorem encoding_length {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B)
    (pair : A × B) : ((encoding ea eb).encode pair).length =
      (ea.encode pair.1).length + (eb.encode pair.2).length + 1 := encode_length _ _

end ProductMachine

namespace FilterMapMachine

abbrev Stack := ListMachine.Stack
abbrev Label := ListMachine.Label
abbrev alphabet := ListMachine.alphabet

def computer {A B : Type} [Fintype A] [Fintype B] (f : A → Option B) (default : B) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet A B
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Label
  main := .scan
  σ := Option A × Option B
  initialState := (none, none)
  m
    | .scan => .pop .input (fun _ head => (head, head.bind f))
        (.branch (fun state => state.1.isSome)
          (.branch (fun state => state.2.isSome)
            (.push .temporary (fun state => state.2.getD default)
              (.load (fun _ => (none, none)) (.goto (fun _ => .scan))))
            (.load (fun _ => (none, none)) (.goto (fun _ => .scan))))
          (.load (fun _ => (none, none)) (.goto (fun _ => .reverse))))
    | .reverse => .pop .temporary (fun _ head => (none, head))
        (.branch (fun state => state.2.isSome)
          (.push .output (fun state => state.2.getD default)
            (.load (fun _ => (none, none)) (.goto (fun _ => .reverse))))
          (.load (fun _ => (none, none)) .halt))

def cfg {A B : Type} [Fintype A] [Fintype B] (f : A → Option B) (default : B)
    (label : Label) (input : List A) (temporary output : List B) : (computer f default).Cfg where
  l := some label
  var := (none, none)
  stk
    | .input => input
    | .temporary => temporary
    | .output => output

variable {A B : Type} [Fintype A] [Fintype B] (f : A → Option B) (default : B)

theorem init_eq_cfg (input : List A) :
    initList (computer f default) input = cfg f default .scan input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step (a : A) (input : List A) (temporary output : List B) :
    (computer f default).step (cfg f default .scan (a :: input) temporary output) =
      some (cfg f default .scan input ((f a).toList ++ temporary) output) := by
  cases hf : f a <;>
    (apply congrArg some; apply MachineEmbedding.cfg_ext
     · simp [computer, cfg, TM2.stepAux, hf]
     · simp [computer, cfg, TM2.stepAux, hf]
     · funext k; cases k <;> simp [computer, cfg, TM2.stepAux, hf])

theorem scan_nil_step (temporary output : List B) :
    (computer f default).step (cfg f default .scan [] temporary output) =
      some (cfg f default .reverse [] temporary output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_cons_step (b : B) (temporary output : List B) :
    (computer f default).step (cfg f default .reverse [] (b :: temporary) output) =
      some (cfg f default .reverse [] temporary (b :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_nil_step (output : List B) :
    (computer f default).step (cfg f default .reverse [] [] output) =
      some (haltList (computer f default) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def scan_run (input : List A) (temporary output : List B) :
    EvalsToInTime (computer f default).step (cfg f default .scan input temporary output)
      (some (cfg f default .reverse [] ((input.filterMap f).reverse ++ temporary) output))
      (input.length + 1) := by
  induction input generalizing temporary with
  | nil => exact ⟨⟨1, scan_nil_step f default temporary output⟩, le_refl _⟩
  | cons a input ih =>
    have hcons : (input.filterMap f).reverse ++ (f a).toList =
        ((a :: input).filterMap f).reverse := by
      cases hf : f a <;> simp [ hf]
    let htail := ih ((f a).toList ++ temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      scan_cons_step, ← List.append_assoc, hcons] using htail.evals_in_steps

def reverse_run (temporary output : List B) :
    EvalsToInTime (computer f default).step (cfg f default .reverse [] temporary output)
      (some (haltList (computer f default) (temporary.reverse ++ output))) (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, reverse_nil_step f default output⟩, le_refl _⟩
  | cons b temporary ih =>
    let htail := ih (b :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def computer_outputs (input : List A) :
    TM2OutputsInTime (computer f default) input (some (input.filterMap f)) (2 * input.length + 2) := by
  have hs : EvalsToInTime (computer f default).step (initList (computer f default) input)
      (some (cfg f default .reverse [] (input.filterMap f).reverse [])) (input.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using scan_run f default input [] []
  have hr : EvalsToInTime (computer f default).step
      (cfg f default .reverse [] (input.filterMap f).reverse [])
      (some (haltList (computer f default) (input.filterMap f))) ((input.filterMap f).length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      reverse_run f default (input.filterMap f).reverse []
  have h := EvalsToInTime.trans (computer f default).step _ _ _ _ _ hs hr
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by have := List.length_filterMap_le f input; omega)⟩

end FilterMapMachine

noncomputable def encodedFilterMapComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (f : A → B)
    (letters : ea.Γ → Option eb.Γ) (default : eb.Γ)
    (hword : ∀ a, (ea.encode a).filterMap letters = eb.encode (f a)) :
    TM2ComputableInPolyTime ea eb f := by
  letI := ea.ΓFin
  letI := eb.ΓFin
  exact {
    tm := FilterMapMachine.computer letters default
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 2 * Polynomial.X + 2
    outputsFun a := by
      change TM2OutputsInTime (FilterMapMachine.computer letters default) ((ea.encode a).map id)
        (some ((eb.encode (f a)).map id)) ((2 * Polynomial.X + 2).eval (ea.encode a).length)
      simpa [hword a] using FilterMapMachine.computer_outputs letters default (ea.encode a)
  }

noncomputable def encodedMapComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (f : A → B)
    (letters : ea.Γ → eb.Γ) (default : eb.Γ)
    (hword : ∀ a, (ea.encode a).map letters = eb.encode (f a)) :
    TM2ComputableInPolyTime ea eb f := by
  letI := ea.ΓFin
  letI := eb.ΓFin
  exact {
    tm := ListMachine.mapComputer letters default
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 2 * Polynomial.X + 2
    outputsFun a := by
      change TM2OutputsInTime (ListMachine.mapComputer letters default) ((ea.encode a).map id)
        (some ((eb.encode (f a)).map id)) ((2 * Polynomial.X + 2).eval (ea.encode a).length)
      simpa [hword a] using ListMachine.mapComputer_outputs letters default (ea.encode a)
  }

noncomputable def productFirstComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (default : ea.Γ) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea eb) ea Prod.fst :=
  encodedFilterMapComputableInPolyTime _ _ _ ProductMachine.leftLetter default (fun _ => ProductMachine.left_encode _ _)

noncomputable def productSecondComputableInPolyTime {A B : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (default : eb.Γ) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea eb) eb Prod.snd :=
  encodedFilterMapComputableInPolyTime _ _ _ ProductMachine.rightLetter default (fun _ => ProductMachine.right_encode _ _)

end ImpDichotomy.Complexity

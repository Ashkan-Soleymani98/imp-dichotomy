import ImpDichotomy.Complexity.MachineClosure

/-!
# Actual finite TM2 machines for mapping lists

The machine consumes its input into a reversed temporary stack, applying the
fixed symbol function once per input symbol, then reverses the temporary stack
onto the output. It restores its finite internal state and empties both input
and temporary stacks. The checked execution bound is `2*input.length + 2`.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

def listEncoding (A : Type) [Fintype A] : FinEncoding (List A) where
  Γ := A
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

theorem listEncoding_bool : listEncoding Bool = bitsEncoding := rfl

namespace ListMachine

inductive Stack
  | input
  | temporary
  | output
  deriving DecidableEq, Fintype

inductive Label
  | scan
  | reverse
  deriving DecidableEq, Fintype

def alphabet (A B : Type) : Stack → Type
  | .input => A
  | .temporary | .output => B

def mapComputer {A B : Type} [Fintype A] [Fintype B] (f : A → B) (default : B) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet A B
  Λ := Label
  main := .scan
  σ := Option B
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype A)
  m
    | .scan => .pop .input (fun _ head => head.map f)
        (.branch Option.isSome
          (.push .temporary (fun state => state.getD default)
            (.load (fun _ => none) (.goto (fun _ => .scan))))
          (.load (fun _ => none) (.goto (fun _ => .reverse))))
    | .reverse => .pop .temporary (fun _ head => head)
        (.branch Option.isSome
          (.push .output (fun state => state.getD default)
            (.load (fun _ => none) (.goto (fun _ => .reverse))))
          (.load (fun _ => none) .halt))

def cfg {A B : Type} [Fintype A] [Fintype B] (f : A → B) (default : B)
    (label : Label) (input : List A) (temporary output : List B) :
    (mapComputer f default).Cfg where
  l := some label
  var := none
  stk
    | .input => input
    | .temporary => temporary
    | .output => output

theorem init_eq_cfg {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (input : List A) :
    initList (mapComputer f default) input = cfg f default .scan input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (a : A) (input : List A) (temporary output : List B) :
    (mapComputer f default).step (cfg f default .scan (a :: input) temporary output) =
      some (cfg f default .scan input (f a :: temporary) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_nil_step {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (temporary output : List B) :
    (mapComputer f default).step (cfg f default .scan [] temporary output) =
      some (cfg f default .reverse [] temporary output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_cons_step {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (b : B) (temporary output : List B) :
    (mapComputer f default).step (cfg f default .reverse [] (b :: temporary) output) =
      some (cfg f default .reverse [] temporary (b :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_nil_step {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (output : List B) :
    (mapComputer f default).step (cfg f default .reverse [] [] output) =
      some (haltList (mapComputer f default) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def scan_run {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (input : List A) (temporary output : List B) :
    EvalsToInTime (mapComputer f default).step (cfg f default .scan input temporary output)
      (some (cfg f default .reverse [] ((input.map f).reverse ++ temporary) output))
      (input.length + 1) := by
  induction input generalizing temporary with
  | nil => exact {
      steps := 1
      evals_in_steps := scan_nil_step f default temporary output
      steps_le_m := le_refl _
    }
  | cons a input ih =>
    let htail := ih (f a :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      scan_cons_step, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def reverse_run {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (temporary output : List B) :
    EvalsToInTime (mapComputer f default).step (cfg f default .reverse [] temporary output)
      (some (haltList (mapComputer f default) (temporary.reverse ++ output)))
      (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact {
      steps := 1
      evals_in_steps := reverse_nil_step f default output
      steps_le_m := le_refl _
    }
  | cons b temporary ih =>
    let htail := ih (b :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc,
      List.singleton_append] using htail.evals_in_steps

def mapComputer_outputs {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) (input : List A) :
    TM2OutputsInTime (mapComputer f default) input (some (input.map f))
      (2 * input.length + 2) := by
  have hf : EvalsToInTime (mapComputer f default).step
      (initList (mapComputer f default) input)
      (some (cfg f default .reverse [] (input.map f).reverse [])) (input.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using scan_run f default input [] []
  have hs : EvalsToInTime (mapComputer f default).step
      (cfg f default .reverse [] (input.map f).reverse [])
      (some (haltList (mapComputer f default) (input.map f))) (input.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse,
      List.length_map] using reverse_run f default (input.map f).reverse []
  let h := EvalsToInTime.trans (mapComputer f default).step _ _ _ _ _ hf hs
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  omega

noncomputable def mapComputableInPolyTimeOfDefault {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (default : B) :
    TM2ComputableInPolyTime (listEncoding A) (listEncoding B) (List.map f) where
  tm := mapComputer f default
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    change TM2OutputsInTime (mapComputer f default) (input.map id)
      (some ((input.map f).map id)) ((2 * Polynomial.X + 2).eval input.length)
    simpa using mapComputer_outputs f default input

noncomputable def mapComputableInPolyTimeOfEmpty {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (hB : ¬ Nonempty B) :
    TM2ComputableInPolyTime (listEncoding A) (listEncoding B) (List.map f) where
  tm := idComputer (listEncoding A)
  inputAlphabet := Equiv.refl _
  outputAlphabet := {
    toFun := f
    invFun := fun b => False.elim (hB ⟨b⟩)
    left_inv := fun a => False.elim (hB ⟨f a⟩)
    right_inv := fun b => False.elim (hB ⟨b⟩)
  }
  time := 1
  outputsFun input := by
    cases input with
    | nil => exact {
        steps := 1
        evals_in_steps := rfl
        steps_le_m := by simp
      }
    | cons a _ => exact False.elim (hB ⟨f a⟩)

end ListMachine

/-- Every fixed function between finite alphabets maps lists in actual machine
polynomial time, including empty alphabets. -/
noncomputable def listMapComputableInPolyTime {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) :
    TM2ComputableInPolyTime (listEncoding A) (listEncoding B) (List.map f) := by
  classical
  by_cases hB : Nonempty B
  · exact ListMachine.mapComputableInPolyTimeOfDefault f hB.some
  · exact ListMachine.mapComputableInPolyTimeOfEmpty f hB

theorem polynomialTime_listMap {A B : Type} [Fintype A] [Fintype B] (f : A → B) :
    PolynomialTime (listEncoding A) (listEncoding B) (List.map f) :=
  ⟨listMapComputableInPolyTime f⟩

end ImpDichotomy.Complexity

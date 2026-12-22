import ImpDichotomy.Complexity.MachineFiniteAutomaton
import ImpDichotomy.Complexity.MachineFoldEncoding

/-! # Reframing a finite-symbol certificate as a delimited list

The program pushes a data symbol and an element separator per input symbol,
then reverses the work stack. It uses no default element of the domain,
including when that domain is empty.
-/

namespace ImpDichotomy.Complexity.CertificateListMachine

open Turing Computability MachineComposition

inductive Stack | input | temporary | output deriving DecidableEq, Fintype
inductive Label | scan | reverse deriving DecidableEq, Fintype

def recode {D : Type} : List D → List (FoldMachine.ListSymbol D)
  | [] => []
  | a :: rest => .data a :: .separator :: recode rest

@[simp] theorem recode_length {D : Type} (word : List D) : (recode word).length = 2 * word.length := by
  induction word with
  | nil => rfl
  | cons a word ih => simp [recode, ih]; omega

variable {D : Type} [Fintype D]

def alphabet (D : Type) : Stack → Type
  | .input => D
  | .temporary | .output => FoldMachine.ListSymbol D

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet D
  Γk₀Fin := inferInstanceAs (Fintype D)
  Λ := Label
  main := .scan
  σ := Option (FoldMachine.ListSymbol D)
  initialState := none
  m
    | .scan => .pop .input (fun _ head => head.map .data)
      (.branch Option.isSome
        (.push .temporary (fun state => state.getD .separator)
          (.push .temporary (fun _ => .separator)
            (.load (fun _ => none) (.goto (fun _ => .scan)))))
        (.load (fun _ => none) (.goto (fun _ => .reverse))))
    | .reverse => .pop .temporary (fun _ head => head)
      (.branch Option.isSome
        (.push .output (fun state => state.getD .separator)
          (.load (fun _ => none) (.goto (fun _ => .reverse))))
        (.load (fun _ => none) .halt))

def cfg (label : Label) (input : List D) (temporary output : List (FoldMachine.ListSymbol D)) :
    (computer (D := D)).Cfg where
  l := some label
  var := none
  stk | .input => input | .temporary => temporary | .output => output

macro "prove_certificate_list_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k <;> rfl))

theorem init_eq_cfg (input : List D) : initList (computer (D := D)) input = cfg .scan input [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_cons_step (head : D) (input : List D) (temporary output : List (FoldMachine.ListSymbol D)) :
    (computer (D := D)).step (cfg .scan (head :: input) temporary output) =
      some (cfg .scan input (.separator :: .data head :: temporary) output) := by prove_certificate_list_step

theorem scan_nil_step (temporary output : List (FoldMachine.ListSymbol D)) :
    (computer (D := D)).step (cfg .scan [] temporary output) = some (cfg .reverse [] temporary output) := by
  prove_certificate_list_step

theorem reverse_cons_step (head : FoldMachine.ListSymbol D) (temporary output : List (FoldMachine.ListSymbol D)) :
    (computer (D := D)).step (cfg .reverse [] (head :: temporary) output) =
      some (cfg .reverse [] temporary (head :: output)) := by prove_certificate_list_step

theorem reverse_nil_step (output : List (FoldMachine.ListSymbol D)) :
    (computer (D := D)).step (cfg .reverse [] [] output) = some (haltList (computer (D := D)) output) := by
  prove_certificate_list_step

def scan_run (input : List D) (temporary output : List (FoldMachine.ListSymbol D)) :
    EvalsToInTime (computer (D := D)).step (cfg .scan input temporary output)
      (some (cfg .reverse [] ((recode input).reverse ++ temporary) output)) (input.length + 1) := by
  induction input generalizing temporary with
  | nil => exact ⟨⟨1, scan_nil_step _ _⟩, le_refl _⟩
  | cons head input ih =>
    let ht := ih (.separator :: .data head :: temporary)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, scan_cons_step,
      recode, List.reverse_cons, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def reverse_run (temporary output : List (FoldMachine.ListSymbol D)) :
    EvalsToInTime (computer (D := D)).step (cfg .reverse [] temporary output)
      (some (haltList (computer (D := D)) (temporary.reverse ++ output))) (temporary.length + 1) := by
  induction temporary generalizing output with
  | nil => exact ⟨⟨1, reverse_nil_step _⟩, le_refl _⟩
  | cons head temporary ih =>
    let ht := ih (head :: output)
    refine ⟨⟨ht.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ht.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, reverse_cons_step,
      List.reverse_cons, List.append_assoc, List.singleton_append] using ht.evals_in_steps

def computer_outputs (input : List D) :
    TM2OutputsInTime (computer (D := D)) input (some (recode input)) (3 * input.length + 2) := by
  have hs := scan_run input [] []
  rw [← init_eq_cfg] at hs
  simp only [List.append_nil] at hs
  have hr := reverse_run (recode input).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, recode_length] at hr
  have h := EvalsToInTime.trans (computer (D := D)).step _ _ _ _ _ hs hr
  exact ⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩

theorem encodeList_singleton (input : List D) :
    FoldMachine.encodeList (singletonEncoding D) input = recode input := by
  induction input with
  | nil => rfl
  | cons a input ih => simpa only [FoldMachine.encodeList_cons, singletonEncoding, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, recode] using congrArg (List.cons (.data a) ∘ List.cons .separator) ih

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (listEncoding D) (FoldMachine.listEncoding (singletonEncoding D)) id where
  tm := computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3 * Polynomial.X + 2
  outputsFun input := by
    change TM2OutputsInTime (computer (D := D)) (input.map id)
      (some ((FoldMachine.encodeList (singletonEncoding D) input).map id)) _
    simpa only [List.map_id, encodeList_singleton, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] using computer_outputs input

end ImpDichotomy.Complexity.CertificateListMachine

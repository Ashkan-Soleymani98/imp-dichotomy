import ImpDichotomy.Complexity.MachineFoldEncoding
import ImpDichotomy.Complexity.MachinePrepend
import ImpDichotomy.Complexity.MachineGeneralComposition

/-!
# Actual word reversal and operations on encoded lists

Word reversal uses a two-stack finite machine. Together with fixed prefixing,
it gives fixed suffixing. Filtering a tagged pair gives list concatenation;
fixed suffixing supplies the separator even for an empty singleton element.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace ReverseWordMachine

inductive Stack | input | output deriving DecidableEq, Fintype

def computer {A : Type} [Fintype A] (default : A) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := A
  Γk₀Fin := inferInstance
  Λ := Unit
  main := ()
  σ := Option A
  initialState := none
  m _ := .pop .input (fun _ head => head)
    (.branch Option.isSome
      (.push .output (fun state => state.getD default)
        (.load (fun _ => none) (.goto (fun _ => ()))))
      (.load (fun _ => none) .halt))

def cfg {A : Type} [Fintype A] (default : A) (input output : List A) : (computer default).Cfg where
  l := some ()
  var := none
  stk | .input => input | .output => output

theorem init_eq_cfg {A : Type} [Fintype A] (default : A) (input : List A) :
    initList (computer default) input = cfg default input [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem cons_step {A : Type} [Fintype A] (default a : A) (input output : List A) :
    (computer default).step (cfg default (a :: input) output) =
      some (cfg default input (a :: output)) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem nil_step {A : Type} [Fintype A] (default : A) (output : List A) :
    (computer default).step (cfg default [] output) = some (haltList (computer default) output) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def run {A : Type} [Fintype A] (default : A) (input output : List A) :
    EvalsToInTime (computer default).step (cfg default input output)
      (some (haltList (computer default) (input.reverse ++ output))) (input.length + 1) := by
  induction input generalizing output with
  | nil => exact { steps := 1, evals_in_steps := nil_step default output, steps_le_m := le_rfl }
  | cons a input ih =>
    let h := ih (a :: output)
    refine { steps := h.steps + 1, evals_in_steps := ?_, steps_le_m := ?_ }
    · simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, cons_step,
        List.reverse_cons, List.append_assoc, List.singleton_append] using h.evals_in_steps
    · simpa only [List.length_cons] using Nat.add_le_add_right h.steps_le_m 1

noncomputable def computableInPolyTime {A : Type} [Fintype A] (default : A) :
    TM2ComputableInPolyTime (listEncoding A) (listEncoding A) List.reverse where
  tm := computer default
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun input := by
    have h := run default input []
    rw [← init_eq_cfg] at h
    change TM2OutputsInTime (computer default) (input.map id)
      (some (input.reverse.map id)) ((Polynomial.X + 1 : Polynomial ℕ).eval input.length)
    simpa only [List.map_id, List.append_nil, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] using
      (show TM2OutputsInTime (computer default) input (some (input.reverse ++ [])) (input.length + 1)
        from ⟨h.toEvalsTo, h.steps_le_m⟩)

end ReverseWordMachine

noncomputable def appendFixedWordComputableInPolyTime {A : Type} [Fintype A]
    (default : A) (suffix : List A) :
    TM2ComputableInPolyTime (listEncoding A) (listEncoding A) (fun input => input ++ suffix) := by
  have h := MachineComposition.comp
    (MachineComposition.comp (ReverseWordMachine.computableInPolyTime default)
      (prependListComputableInPolyTime suffix.reverse))
    (ReverseWordMachine.computableInPolyTime default)
  simpa only [Function.comp_def, List.reverse_append, List.reverse_reverse] using h

namespace FoldMachine

def mergeLetter {A : Type} : ProductMachine.Symbol A A → Option A
  | .left a | .right a => some a
  | .separator => none

theorem merge_encode {A : Type} (left right : List A) :
    (ProductMachine.encode left right).filterMap mergeLetter = left ++ right := by
  simp [ProductMachine.encode, List.filterMap_append, List.filterMap_map,
    Function.comp_def, mergeLetter]

noncomputable def appendComputableInPolyTime {A : Type} (e : FinEncoding A) :
    TM2ComputableInPolyTime (ProductMachine.encoding (listEncoding e) (listEncoding e))
      (listEncoding e) (fun pair => pair.1 ++ pair.2) :=
  encodedFilterMapComputableInPolyTime _ _ _ mergeLetter .separator (by
    intro pair
    simpa only [ProductMachine.encoding, listEncoding, encodeList_append] using
      merge_encode (encodeList e pair.1) (encodeList e pair.2))

noncomputable def singletonComputableInPolyTime {A : Type} (e : FinEncoding A) :
    TM2ComputableInPolyTime e (listEncoding e) (fun a => [a]) := by
  letI := e.ΓFin
  let mapped : A → List (ListSymbol e.Γ) := fun a => (e.encode a).map .data
  have hm : TM2ComputableInPolyTime e (Complexity.listEncoding (ListSymbol e.Γ)) mapped :=
    encodedMapComputableInPolyTime _ _ _ ListSymbol.data .separator (fun _ => rfl)
  have h := MachineComposition.comp hm (appendFixedWordComputableInPolyTime
    (ListSymbol.separator : ListSymbol e.Γ) [.separator])
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun a := by
      simpa only [Function.comp_def, mapped, listEncoding, encodeList_cons, encodeList_nil,
        Complexity.listEncoding] using h.outputsFun a
  }

end FoldMachine

end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.MachineFiniteWordLanguage
import ImpDichotomy.Complexity.MachineListMapContext
import ImpDichotomy.Complexity.MachineListIndex
import ImpDichotomy.Semantics

/-!
# Actual fixed relation-table recognition

Resolved argument positions use `Option D`: an absent indexed value can never
match a real relation-table entry. A finite word language contains exactly the
named allowed tuples, so its actual scan also checks arity and tuple order.
Empty tables, false/true nullary relations and empty domains are included.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace ConstraintTableMachine

variable {D : Type} [Fintype D] [DecidableEq D]

def optionalValueAutomaton : FiniteAutomaton (FiniteFilterMachine.Symbol D) (Option D) (Option D) where
  start := none
  step state token := match token with
    | .letter a => some a
    | .success | .failure => state
  finish := id

noncomputable def optionalValueComputableInPolyTime :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding (singletonEncoding D))
      (singletonEncoding (Option D)) (id : Option D → Option D) where
  tm := FiniteAutomatonMachine.computer optionalValueAutomaton
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun result := by
    have h := FiniteAutomatonMachine.computer_outputs (optionalValueAutomaton (D := D))
      (ListIndexMachine.encodeOption (singletonEncoding D) result)
    cases result <;> simpa [ListIndexMachine.optionEncoding, ListIndexMachine.encodeOption,
      FiniteFilterMachine.encode, singletonEncoding, FiniteAutomaton.run,
      optionalValueAutomaton] using h

def resolvedEncoding (Γ : Language D) : FinEncoding (Fin Γ.relationCount × List (Option D)) :=
  ProductMachine.encoding (singletonEncoding (Fin Γ.relationCount)) (FoldMachine.listEncoding (singletonEncoding (Option D)))

instance symbolDecidableEq (Γ : Language D) : DecidableEq (resolvedEncoding Γ).Γ :=
  inferInstanceAs (DecidableEq (ProductMachine.Symbol (Fin Γ.relationCount) (FoldMachine.ListSymbol (Option D))))

noncomputable def dictionary (Γ : Language D) : List (List (resolvedEncoding Γ).Γ) :=
  (List.finRange Γ.relationCount).flatMap (fun r => (Γ.table r).toList.map (fun a =>
    (resolvedEncoding Γ).encode (r, List.ofFn (fun i => some (a i)))))

noncomputable def resolvedCheck (Γ : Language D) (pair : Fin Γ.relationCount × List (Option D)) : Bool :=
  decide ((resolvedEncoding Γ).encode pair ∈ dictionary Γ)

theorem resolvedCheck_eq_true_iff (Γ : Language D) (r : Fin Γ.relationCount) (values : List (Option D)) :
    resolvedCheck Γ (r, values) = true ↔
      ∃ a ∈ Γ.table r, values = List.ofFn (fun i => some (a i)) := by
  simp only [resolvedCheck, decide_eq_true_eq, dictionary, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, _, a, ha, heq⟩
    have hp := (resolvedEncoding Γ).toEncoding.encode_injective heq
    have hs : s = r := congrArg Prod.fst hp
    subst s
    exact ⟨a, Finset.mem_toList.mp ha, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨a, ha, hvalues⟩
    subst values
    exact ⟨r, by simp, a, Finset.mem_toList.mpr ha, rfl⟩

noncomputable def resolvedCheckComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (resolvedEncoding Γ) finEncodingBoolBool (resolvedCheck Γ) := by
  let h := FiniteWordLanguageMachine.computableInPolyTime (dictionary Γ)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun pair := by
      simpa only [listEncoding, resolvedCheck] using h.outputsFun ((resolvedEncoding Γ).encode pair)
  }

end ConstraintTableMachine

end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.MachineListIndexEncoding
import ImpDichotomy.Complexity.MachineListMapContext

/-!
# Actual extraction of a tagged optional value with a fixed fallback

A success tag invokes the checked letter filter after consuming the tag. A
failure tag emits the fixed fallback word. The fallback is fixed program data;
all variable data stays on stacks. Empty output alphabets are handled by an
actual input-consuming machine.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace OptionValueMachine

variable {G : Type} [Fintype G]

def letter : FiniteFilterMachine.Symbol G → Option G
  | .letter a => some a
  | .success | .failure => none

def isSuccess : Option (FiniteFilterMachine.Symbol G) → Bool
  | some .success => true
  | _ => false

def source (default : G) : FinTM2 := FilterMapMachine.computer letter default

def computer (default : G) (fallback : List G) : FinTM2 where
  K := ListMachine.Stack
  k₀ := .input
  k₁ := .output
  Γ := ListMachine.alphabet (FiniteFilterMachine.Symbol G) G
  Γk₀Fin := inferInstanceAs (Fintype (FiniteFilterMachine.Symbol G))
  Λ := Option ListMachine.Label
  main := none
  σ := Option (FiniteFilterMachine.Symbol G) × Option G
  initialState := (none, none)
  m
    | none => .pop .input (fun _ head => (head, none))
        (.branch (fun state => isSuccess state.1)
          (.load (fun _ => (source default).initialState) (.goto (fun _ => some (source default).main)))
          (ConstantWordMachine.pushStack .output fallback
            (.load (fun _ => (source default).initialState) .halt)))
    | some l => MachineComposition.TM2.translate some none ((source default).m l)

def lift (default : G) (fallback : List G) (cfg : (source default).Cfg) : (computer default fallback).Cfg :=
  MachineComposition.TM2.liftCfg some none cfg

theorem source_step (default : G) (fallback : List G) (a b : (source default).Cfg)
    (h : (source default).step a = some b) :
    (computer default fallback).step (lift default fallback a) = some (lift default fallback b) :=
  MachineComposition.TM2.translate_step some none (source default).m (computer default fallback).m
    (fun _ => rfl) a b h

theorem success_step (default : G) (fallback : List G) (word : List G) :
    (computer default fallback).step (initList (computer default fallback)
      (.success :: word.map FiniteFilterMachine.Symbol.letter)) =
      some (lift default fallback (initList (source default) (word.map FiniteFilterMachine.Symbol.letter))) := by
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem failure_step (default : G) (fallback : List G) :
    (computer default fallback).step (initList (computer default fallback) [.failure]) =
      some (haltList (computer default fallback) fallback) := by
  change some (TM2.stepAux (ConstantWordMachine.pushStack ListMachine.Stack.output fallback
    (.load (fun _ => (source default).initialState) .halt)) (some .failure, none)
    (Function.update (initList (computer default fallback) [.failure]).stk ListMachine.Stack.input [])) = _
  rw [ConstantWordMachine.pushStack_stepAux]
  apply congrArg some
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> simp [computer, source, FilterMapMachine.computer, ListMachine.alphabet,
      initList, haltList]

def success_outputs (default : G) (fallback : List G) (word : List G) :
    TM2OutputsInTime (computer default fallback)
      (.success :: word.map FiniteFilterMachine.Symbol.letter) (some word) (2 * word.length + 3) := by
  have hsource := FilterMapMachine.computer_outputs letter default (word.map FiniteFilterMachine.Symbol.letter)
  have hword : (word.map FiniteFilterMachine.Symbol.letter).filterMap letter = word := by
    simp [List.filterMap_map, Function.comp_def, letter]
  rw [hword] at hsource
  have hr := MachineComposition.simulate_evalsToInTime (source default).step
    (computer default fallback).step (lift default fallback) (source_step default fallback) _ _ _ hsource
  have hstart : EvalsToInTime (computer default fallback).step
      (initList (computer default fallback) (.success :: word.map FiniteFilterMachine.Symbol.letter))
      (some (lift default fallback (initList (source default) (word.map FiniteFilterMachine.Symbol.letter)))) 1 :=
    { steps := 1, evals_in_steps := success_step default fallback word, steps_le_m := le_rfl }
  have h := EvalsToInTime.trans _ _ _ _ _ _ hstart hr
  have hhalt : lift default fallback (haltList (source default) word) =
      haltList (computer default fallback) word := rfl
  unfold source at hhalt
  rw [hhalt] at h
  refine ⟨h.toEvalsTo, ?_⟩
  have ht := h.steps_le_m
  simp only [List.length_map] at ht
  omega

end OptionValueMachine

noncomputable def optionGetDComputableInPolyTime {A : Type} (e : FinEncoding A) (fallback : A) :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding e) e (fun result => result.getD fallback) := by
  classical
  letI := e.ΓFin
  by_cases hG : Nonempty e.Γ
  · let default := hG.some
    exact {
      tm := OptionValueMachine.computer default (e.encode fallback)
      inputAlphabet := Equiv.refl _
      outputAlphabet := Equiv.refl _
      time := 2 * Polynomial.X + 3
      outputsFun result := by
        cases result with
        | none =>
          change TM2OutputsInTime (OptionValueMachine.computer default (e.encode fallback))
            ([.failure].map id) (some ((e.encode fallback).map id))
            ((2 * Polynomial.X + 3 : Polynomial ℕ).eval 1)
          have hs := OptionValueMachine.failure_step default (e.encode fallback)
          exact ⟨⟨1, by simpa only [List.map_id] using hs⟩, by simp⟩
        | some a =>
          change TM2OutputsInTime (OptionValueMachine.computer default (e.encode fallback))
            ((.success :: (e.encode a).map FiniteFilterMachine.Symbol.letter).map id)
            (some ((e.encode a).map id))
            ((2 * Polynomial.X + 3 : Polynomial ℕ).eval
              (.success :: (e.encode a).map FiniteFilterMachine.Symbol.letter).length)
          have h := OptionValueMachine.success_outputs default (e.encode fallback) (e.encode a)
          have h' : TM2OutputsInTime (OptionValueMachine.computer default (e.encode fallback))
              (.success :: (e.encode a).map FiniteFilterMachine.Symbol.letter)
              (some (e.encode a)) (2 * ((e.encode a).length + 1) + 3) :=
            ⟨h.1, by have ht := h.2; omega⟩
          simpa using h'
    }
  · apply emptyEncodedOutputComputableInPolyTime
    intro result
    cases hw : e.encode (result.getD fallback) with
    | nil => rfl
    | cons a _ => exact False.elim (hG ⟨a⟩)

end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.MachineFoldBounded

/-!
# Polynomial-time finite-machine folds

The empty state alphabet is handled by an actual input-consuming machine;
all state encodings are then empty. Otherwise the general framed program
uses a fixed default letter only to totalize finite-control emissions.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace EmptyOutputMachine

inductive Stack
  | input | output
  deriving DecidableEq, Fintype

def alphabet (A B : Type) : Stack → Type
  | .input => A
  | .output => B

def computer (A B : Type) [Fintype A] : FinTM2 where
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
      (.load (fun _ => none) .halt))

def cfg {A B : Type} [Fintype A] (input : List A) : (computer A B).Cfg where
  l := some ()
  var := none
  stk
    | .input => input
    | .output => []

theorem init_eq_cfg {A B : Type} [Fintype A] (input : List A) :
    initList (computer A B) input = cfg input := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem cons_step {A B : Type} [Fintype A] (head : A) (input : List A) :
    (computer A B).step (cfg (head :: input)) = some (cfg input) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem nil_step {A B : Type} [Fintype A] :
    (computer A B).step (cfg []) = some (haltList (computer A B) []) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def outputs {A B : Type} [Fintype A] (input : List A) :
    TM2OutputsInTime (computer A B) input (some []) (input.length + 1) := by
  induction input with
  | nil => exact ⟨⟨1, by simpa only [init_eq_cfg] using (nil_step (A := A) (B := B))⟩, le_refl _⟩
  | cons head input ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      init_eq_cfg, cons_step] using ih.evals_in_steps

end EmptyOutputMachine

namespace FoldMachine

noncomputable def computableInPolyTimeOfEmptyStateAlphabet {A S : Type}
    (eA : FinEncoding A) (eS : FinEncoding S) (step : A × S → S)
    (hempty : ¬ Nonempty eS.Γ) :
    TM2ComputableInPolyTime (inputEncoding eA eS) eS (fun pair => fold step pair.1 pair.2) := by
  letI := eA.ΓFin
  letI := eS.ΓFin
  exact {
    tm := EmptyOutputMachine.computer (InputSymbol eA.Γ eS.Γ) eS.Γ
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun pair := by
      have hnil : eS.encode (fold step pair.1 pair.2) = [] := by
        cases h : eS.encode (fold step pair.1 pair.2) with
        | nil => rfl
        | cons letter rest => exact False.elim (hempty ⟨letter⟩)
      change TM2OutputsInTime (EmptyOutputMachine.computer (InputSymbol eA.Γ eS.Γ) eS.Γ)
        (((inputEncoding eA eS).encode pair).map id)
        (some ((eS.encode (fold step pair.1 pair.2)).map id)) _
      rw [hnil]
      simpa only [List.map_id, List.map_nil, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        EmptyOutputMachine.outputs (B := eS.Γ) ((inputEncoding eA eS).encode pair)
  }

end FoldMachine

/-- A genuine finite TM2 fold compiler. The size hypothesis concerns exactly
the values at actual list prefixes; execution time is supplied separately by
the checked source program. Empty lists, empty element words and empty finite
encoding alphabets are included. -/
noncomputable def foldComputableInPolyTime {A S : Type}
    (eA : FinEncoding A) (eS : FinEncoding S) (step : A × S → S)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding eA eS) eS step)
    (bound : Polynomial ℕ) (hsize : FoldMachine.PrefixSizeBound eA eS step bound) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding eA eS) eS
      (fun pair => FoldMachine.fold step pair.1 pair.2) := by
  classical
  by_cases hnonempty : Nonempty eS.Γ
  · exact FoldMachine.computableInPolyTimeOfDefault eA eS step hf hnonempty.some bound hsize
  · exact FoldMachine.computableInPolyTimeOfEmptyStateAlphabet eA eS step hnonempty

theorem polynomialTime_fold {A S : Type}
    (eA : FinEncoding A) (eS : FinEncoding S) (step : A × S → S)
    (hf : PolynomialTime (ProductMachine.encoding eA eS) eS step)
    (bound : Polynomial ℕ) (hsize : FoldMachine.PrefixSizeBound eA eS step bound) :
    PolynomialTime (FoldMachine.inputEncoding eA eS) eS
      (fun pair => FoldMachine.fold step pair.1 pair.2) := by
  rcases hf with ⟨hf⟩
  exact ⟨foldComputableInPolyTime eA eS step hf bound hsize⟩

end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.MachineListIndexPredecessor

/-!
# Dynamic binary-index lookup on an actual finite TM2 machine

Each recursive execution consumes one encoded list item. Binary predecessor
is run only after this consumption, so even an exponentially large index
cannot cause a value-sized loop. The uniform bound is quadratic in the full
encoded list-and-index input length.
-/

namespace ImpDichotomy.Complexity.ListIndexMachine

open Turing Computability MachineComposition

variable {A : Type} [Fintype A]

local notation "M" => computer (A := A)
local notation "C" => cfg (A := A)

private def oneStep {start finish : (M).Cfg} (h : (M).step start = some finish) :
    EvalsToInTime (M).step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

private def within {start : (M).Cfg} {finish : Option (M).Cfg} {m n : ℕ}
    (h : EvalsToInTime (M).step start finish m) (hle : m ≤ n) :
    EvalsToInTime (M).step start finish n := ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

theorem check_zero_word_step (word : List A) (queue : List (FoldMachine.ListSymbol A)) :
    (M).step (C (.inr .check) [] [] [] [] (word.map .data ++ .separator :: queue) [] [] []) =
      some (C (.inr .collectFound) [] [] [] [] (word.map .data ++ .separator :: queue) [] [] []) := by
  cases word <;> exact check_zero_step _ _

theorem check_positive_word_step (word : List A) (queue : List (FoldMachine.ListSymbol A))
    (counter : Bits) (hcounter : counter ≠ []) :
    (M).step (C (.inr .check) [] counter [] [] (word.map .data ++ .separator :: queue) [] [] []) =
      some (C (.inr .skip) [] counter [] [] (word.map .data ++ .separator :: queue) [] [] []) := by
  cases counter with
  | nil => exact False.elim (hcounter rfl)
  | cons bit counter => cases word <;> exact check_positive_step _ _ bit counter

def loopBudget (n : ℕ) : ℕ := 20 * (n + 1) + 20

local instance encodingAlphabet {X : Type} (eX : FinEncoding X) : Fintype eX.Γ := eX.ΓFin

noncomputable def loop_run {X : Type} (eX : FinEncoding X) (xs : List X) (index size : ℕ)
    (hlist : (FoldMachine.encodeList eX xs).length ≤ size) (hindex : (encodeNat index).length ≤ size) :
    EvalsToInTime (computer (A := eX.Γ)).step
      (cfg (.inr .check) [] (encodeNat index) [] [] (FoldMachine.encodeList eX xs) [] [] [])
      (some (haltList (computer (A := eX.Γ)) (encodeOption eX xs[index]?)))
      ((xs.length + 1) * loopBudget size) := by
  induction xs generalizing index with
  | nil =>
    have h := EvalsToInTime.trans (computer (A := eX.Γ)).step _ _ _ _ _
      (oneStep (check_nil_step (encodeNat index))) (clearNone_run (A := eX.Γ) (encodeNat index))
    have hb : (encodeNat index).length + 1 + 1 ≤ loopBudget size := by dsimp [loopBudget]; omega
    simpa only [List.length_nil, Nat.zero_add, Nat.one_mul, List.getElem?_nil,
      encodeOption, Option.map_none, FiniteFilterMachine.encode] using within h hb
  | cons x xs ih =>
    have hlength : (FoldMachine.encodeList eX (x :: xs)).length =
        (eX.encode x).length + (FoldMachine.encodeList eX xs).length + 1 := by
      simp only [FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons]
      omega
    have hitem : (eX.encode x).length ≤ size := by omega
    have hrest : (FoldMachine.encodeList eX xs).length ≤ size := by omega
    cases index with
    | zero =>
      have hz : encodeNat 0 = [] := (encodeNat_eq_nil_iff 0).mpr rfl
      have h := EvalsToInTime.trans (computer (A := eX.Γ)).step _ _ _ _ _
        (oneStep (check_zero_word_step (eX.encode x) (FoldMachine.encodeList eX xs)))
        (found_run (eX.encode x) (FoldMachine.encodeList eX xs))
      have hb : 2 * (eX.encode x).length + (FoldMachine.encodeList eX xs).length + 3 + 1 ≤
          loopBudget size := by dsimp [loopBudget]; omega
      have hm : loopBudget size ≤ ((x :: xs).length + 1) * loopBudget size := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (loopBudget size)
          (show 1 ≤ (x :: xs).length + 1 by omega)
      simpa only [hz, FoldMachine.encodeList_cons, List.getElem?_cons_zero, encodeOption,
        Option.map_some, FiniteFilterMachine.encode] using within h (hb.trans hm)
    | succ n =>
      have hnonempty : encodeNat (n + 1) ≠ [] := by
        intro h
        have hzero := (encodeNat_eq_nil_iff (n + 1)).mp h
        omega
      have hcheck := oneStep (check_positive_word_step (eX.encode x) (FoldMachine.encodeList eX xs)
        (encodeNat (n + 1)) hnonempty)
      have hskip := skip_run (eX.encode x) (FoldMachine.encodeList eX xs) (encodeNat (n + 1))
      have hdecrement := decrement_run n (FoldMachine.encodeList eX xs)
      have h1 := EvalsToInTime.trans (computer (A := eX.Γ)).step _ _ _ _ _ hcheck hskip
      have hp := EvalsToInTime.trans (computer (A := eX.Γ)).step _ _ _ _ _ h1 hdecrement
      have hbody : 8 * (encodeNat (n + 1)).length + 17 + ((eX.encode x).length + 1 + 1) ≤
          loopBudget size := by dsimp [loopBudget]; omega
      have htail := ih n hrest ((predecessor_length n).trans hindex)
      have h := EvalsToInTime.trans (computer (A := eX.Γ)).step _ _ _ _ _ hp htail
      refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

noncomputable def computer_outputs {X : Type} (eX : FinEncoding X) (xs : List X) (index : ℕ) :
    TM2OutputsInTime (computer (A := eX.Γ)) ((inputEncoding eX).encode (xs, index))
      (some (encodeOption eX xs[index]?))
      (100 * (((inputEncoding eX).encode (xs, index)).length + 1)^2) := by
  let n := ((inputEncoding eX).encode (xs, index)).length
  have hn : n = (FoldMachine.encodeList eX xs).length + (encodeNat index).length + 1 :=
    ProductMachine.encoding_length _ _ _
  have hl : (FoldMachine.encodeList eX xs).length ≤ n := by omega
  have hi : (encodeNat index).length ≤ n := by omega
  have hc : xs.length ≤ n := (FoldMachine.length_le_encodeList_length eX xs).trans hl
  have hinitial := initialize_run (FoldMachine.encodeList eX xs) (encodeNat index)
  have hloop := loop_run eX xs index n hl hi
  have h := EvalsToInTime.trans (computer (A := eX.Γ)).step _ _ _ _ _ hinitial hloop
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hcount : (xs.length + 1) * loopBudget n ≤ (n + 1) * loopBudget n :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hc 1)
  have hcube : n + 1 ≤ (n + 1)^2 := by
    have hpos : 1 ≤ n + 1 := by omega
    simpa only [Nat.one_mul, pow_two] using Nat.mul_le_mul_right (n + 1) hpos
  change (xs.length + 1) * loopBudget n +
      (2 * ((FoldMachine.encodeList eX xs).length + (encodeNat index).length) + 4) ≤ 100 * (n + 1)^2
  dsimp [loopBudget] at hcount ⊢
  nlinarith only [hcount, hcube, hn]

noncomputable def computableInPolyTime {X : Type} (eX : FinEncoding X) :
    TM2ComputableInPolyTime (inputEncoding eX) (optionEncoding eX)
      (fun pair : List X × ℕ => pair.1[pair.2]?) where
  tm := computer (A := eX.Γ)
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 100 * (Polynomial.X + 1)^2
  outputsFun pair := by
    change TM2OutputsInTime (computer (A := eX.Γ)) (((inputEncoding eX).encode pair).map id)
      (some ((encodeOption eX pair.1[pair.2]?).map id)) _
    simpa only [List.map_id, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using computer_outputs eX pair.1 pair.2

theorem polynomialTime {X : Type} (eX : FinEncoding X) :
    PolynomialTime (inputEncoding eX) (optionEncoding eX) (fun pair : List X × ℕ => pair.1[pair.2]?) :=
  ⟨computableInPolyTime eX⟩

end ImpDichotomy.Complexity.ListIndexMachine

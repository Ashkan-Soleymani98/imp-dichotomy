import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineAssignedPolynomial
import ImpDichotomy.Complexity.MachineListMapContext

/-! # Actual first-match search with an encoded payload

The payload remains on a stack. Only the success flag is Boolean, and a
checked predicate machine decides whether the next input item is selected.
The result carries a fixed fallback when absent, keeping the function total
without an inhabitance requirement on the encoding alphabet.
-/

namespace ImpDichotomy.Complexity.FindFirstMachine

open Turing Computability MachineComposition

variable {A : Type}

def resultEncoding (ea : FinEncoding A) : FinEncoding (Bool × A) :=
  ProductMachine.encoding finEncodingBoolBool ea

def select (predicate : A → Bool) (fallback : A) : List A → Bool × A
  | [] => (false, fallback)
  | a :: xs => if predicate a then (true, a) else select predicate fallback xs

def step (predicate : A → Bool) (pair : A × (Bool × A)) : Bool × A :=
  if pair.2.1 then pair.2 else if predicate pair.1 then (true, pair.1) else pair.2

theorem fold_step (predicate : A → Bool) (xs : List A) (state : Bool × A) :
    FoldMachine.fold (step predicate) xs state =
      if state.1 then state else select predicate state.2 xs := by
  induction xs generalizing state with
  | nil => cases state with | mk flag a => cases flag <;> rfl
  | cons a xs ih =>
    rw [FoldMachine.fold_cons, ih]
    rcases state with ⟨flag, fallback⟩
    cases flag <;> by_cases ha : predicate a <;> simp [step, select, ha]

theorem select_payload (predicate : A → Bool) (fallback : A) (xs : List A) :
    (select predicate fallback xs).2 = fallback ∨ (select predicate fallback xs).2 ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    by_cases ha : predicate a
    · simp only [select, ha, ↓reduceIte]
      exact Or.inr List.mem_cons_self
    · simp only [select, ha, Bool.false_eq_true, ↓reduceIte]
      exact ih.imp_right (List.mem_cons_of_mem a)

theorem select_first_getElem (predicate : A → Bool) (fallback : A) (xs : List A)
    (i : ℕ) (hi : i < xs.length) (hp : predicate xs[i] = true)
    (hbefore : ∀ j (hj : j < i), predicate (xs[j]'(hj.trans hi)) = false) :
    select predicate fallback xs = (true, xs[i]) := by
  induction xs generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a xs ih =>
    cases i with
    | zero =>
      have ha : predicate a = true := by simpa only [List.getElem_cons_zero] using hp
      simp only [select, ha, ↓reduceIte, List.getElem_cons_zero]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have ha : predicate a = false := by simpa using hbefore 0 (by omega)
      have hp' : predicate xs[i] = true := by simpa using hp
      have hb : ∀ j (hj : j < i), predicate (xs[j]'(hj.trans hi')) = false := by
        intro j hj
        simpa using hbefore (j+1) (Nat.succ_lt_succ hj)
      simpa only [select, ha, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ] using
        ih i hi' hp' hb

theorem select_first_ofFn {n : ℕ} (predicate : A → Bool) (fallback : A) (g : Fin n → A)
    (p : Fin n) (hp : predicate (g p) = true)
    (hbefore : ∀ i : Fin n, i < p → predicate (g i) = false) :
    select predicate fallback (List.ofFn g) = (true, g p) := by
  have hi : p.val < (List.ofFn g).length := by rw [List.length_ofFn]; exact p.isLt
  have h := select_first_getElem predicate fallback (List.ofFn g) p.val hi
    (by simpa using hp) (by
      intro j hj
      simpa using hbefore ⟨j, hj.trans p.isLt⟩ hj)
  simpa using h

theorem select_all_false (predicate : A → Bool) (fallback : A) (xs : List A)
    (h : ∀ a ∈ xs, predicate a = false) : select predicate fallback xs = (false, fallback) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [select, h a List.mem_cons_self]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

noncomputable def stepComputableInPolyTime (ea : FinEncoding A) (predicate : A → Bool)
    (hp : TM2ComputableInPolyTime ea finEncodingBoolBool predicate) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (resultEncoding ea)) (resultEncoding ea) (step predicate) := by
  let es := resultEncoding ea
  let ein := ProductMachine.encoding ea es
  have ha := productFirstTotalComputableInPolyTime ea es
  have hs := productSecondTotalComputableInPolyTime ea es
  have hflag := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool ea)
  have htest := MachineComposition.comp ha hp
  have htrue := constantEncodedComputableInPolyTime ein finEncodingBoolBool true
  have hselected := fanoutComputableInPolyTime ProductMachine.Symbol.separator htrue ha
  have hnew := ConditionalMachine.branchComputableInPolyTime ein es .separator htest hselected hs
  simpa only [Function.comp_def, step, ein, es] using
    ConditionalMachine.branchComputableInPolyTime ein es .separator hflag hs hnew

theorem prefixSizeBound (ea : FinEncoding A) (predicate : A → Bool) :
    FoldMachine.PrefixSizeBound ea (resultEncoding ea) (step predicate) (Polynomial.X+2) := by
  intro xs state before after hdecomp
  let N := ((FoldMachine.inputEncoding ea (resultEncoding ea)).encode (xs, state)).length
  have hN : N = (FoldMachine.encodeList ea xs).length + (ea.encode state.2).length + 3 := by
    simp only [N, FoldMachine.inputEncoding, ProductMachine.encoding_length, resultEncoding]
    change (FoldMachine.encodeList ea xs).length + (1+(ea.encode state.2).length+1)+1 = _
    omega
  have hbefore : (FoldMachine.encodeList ea before).length ≤ N := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append] at hN
    omega
  have hstate : (ea.encode state.2).length ≤ N := by omega
  have hout : (ea.encode (FoldMachine.fold (step predicate) before state).2).length ≤ N := by
    rw [fold_step]
    by_cases hflag : state.1
    · simpa only [hflag, ↓reduceIte] using hstate
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]
      rcases select_payload predicate state.2 before with heq | hmem
      · simpa only [heq] using hstate
      · exact (FoldMachine.item_length_le_encodeList_length ea before _ hmem).trans hbefore
  change ((resultEncoding ea).encode _).length ≤ _
  rw [resultEncoding, ProductMachine.encoding_length]
  change 1 + (ea.encode _).length + 1 ≤ _
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
    (show 1+(ea.encode (FoldMachine.fold (step predicate) before state).2).length+1 ≤ N+2 by omega)

noncomputable def computableInPolyTime (ea : FinEncoding A) (fallback : A) (predicate : A → Bool)
    (hp : TM2ComputableInPolyTime ea finEncodingBoolBool predicate) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) (resultEncoding ea) (select predicate fallback) := by
  have hs := stepComputableInPolyTime ea predicate hp
  have hf := foldComputableInPolyTime ea (resultEncoding ea) (step predicate) hs (Polynomial.X+2)
    (prefixSizeBound ea predicate)
  have h := foldFromFixedComputableInPolyTime ea (resultEncoding ea) (step predicate) (false, fallback) hf
  simpa only [fold_step, Bool.false_eq_true, ↓reduceIte] using h

end ImpDichotomy.Complexity.FindFirstMachine

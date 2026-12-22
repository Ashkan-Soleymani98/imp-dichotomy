import ImpDichotomy.Complexity.MachinePinSearchStep

/-! # An actual bounded-size pinning iteration

Each input variable contributes at most one binary pin. The encoded size of
every reached prefix is bounded by three times the original encoded input.
The checked generic fold therefore yields a real finite TM2 polynomial-time
program, independent of any oracle-call-count surrogate.
-/

namespace ImpDichotomy.Complexity.PinSearchMachine

open Turing Computability MachineComposition Algorithm

variable {D Q : Type} [Fintype D]

theorem step_length (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool) (item : ℕ) (state : State D Q) :
    ((stateEncoding eq).encode (step alphabet default oracle (item, state))).length ≤
      ((stateEncoding eq).encode state).length + (finEncodingNatBool.encode item).length + 3 := by
  rcases state with ⟨flag, pins, ctx⟩
  cases flag
  · simp only [step, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [step, ↓reduceIte, update]
    simp only [stateEncoding, contextEncoding, ProductMachine.encoding_length]
    change 1 + (((NumberedPinMachine.pinsEncoding (D := D)).encode
      ((item, (choose alphabet default oracle (item, pins, ctx)).2) :: pins)).length +
      (eq.encode ctx).length + 1) + 1 ≤
      1 + (((NumberedPinMachine.pinsEncoding (D := D)).encode pins).length + (eq.encode ctx).length + 1) + 1 +
        (finEncodingNatBool.encode item).length + 3
    simp only [NumberedPinMachine.pinsEncoding, FoldMachine.listEncoding, FoldMachine.encodeList_cons,
      List.length_append, List.length_map, List.length_cons, NumberedPinMachine.pinEncoding,
      ProductMachine.encoding_length]
    change 1 + ((finEncodingNatBool.encode item).length + 1 + 1 +
      (((FoldMachine.encodeList (ProductMachine.encoding finEncodingNatBool (singletonEncoding D))) pins).length + 1) +
      (eq.encode ctx).length + 1) + 1 ≤ _
    omega

theorem fold_length (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool) (xs : List ℕ) (state : State D Q) :
    ((stateEncoding eq).encode (FoldMachine.fold (step alphabet default oracle) xs state)).length ≤
      ((stateEncoding eq).encode state).length + (FoldMachine.encodeList finEncodingNatBool xs).length + 2*xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons x xs ih =>
    have hi := ih (step alphabet default oracle (x, state))
    have hs := step_length eq alphabet default oracle x state
    rw [FoldMachine.fold_cons]
    simp only [FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons]
    omega

noncomputable def prefixPolynomial : Polynomial ℕ := 3*Polynomial.X

theorem prefixSizeBound (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool) :
    FoldMachine.PrefixSizeBound finEncodingNatBool (stateEncoding eq) (step alphabet default oracle) prefixPolynomial := by
  intro xs state before after hxs
  have hlen := fold_length eq alphabet default oracle before state
  have hbefore : (FoldMachine.encodeList finEncodingNatBool before).length ≤
      (FoldMachine.encodeList finEncodingNatBool xs).length := by
    rw [hxs, FoldMachine.encodeList_append, List.length_append]
    omega
  have hcount := FoldMachine.length_le_encodeList_length finEncodingNatBool before
  simp only [prefixPolynomial, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  simp only [FoldMachine.inputEncoding, ProductMachine.encoding_length]
  change _ ≤ 3*((FoldMachine.encodeList finEncodingNatBool xs).length + ((stateEncoding eq).encode state).length + 1)
  omega

def search (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (pair : List ℕ × Context D Q) : State D Q :=
  FoldMachine.fold (step alphabet default oracle) pair.1 (true, pair.2)

noncomputable def computableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) (contextEncoding eq))
      (stateEncoding eq) (search alphabet default oracle) := by
  let ev := FoldMachine.listEncoding finEncodingNatBool
  let ec := contextEncoding (D := D) eq
  have hv := productFirstTotalComputableInPolyTime ev ec
  have hc := productSecondTotalComputableInPolyTime ev ec
  have ht := constantEncodedComputableInPolyTime (ProductMachine.encoding ev ec) finEncodingBoolBool true
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hc
  have hi := fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hs
  exact MachineComposition.comp hi (foldComputableInPolyTime finEncodingNatBool (stateEncoding eq)
    (step alphabet default oracle) (stepComputableInPolyTime eq alphabet default oracle htime) prefixPolynomial
      (prefixSizeBound eq alphabet default oracle))

def resultOption (state : State D Q) : Option (Pins D) := if state.1 then some state.2.1 else none

omit [Fintype D] in
theorem fold_failure (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (xs : List ℕ) (pins : Pins D) (context : Q) :
    FoldMachine.fold (step alphabet default oracle) xs (false, pins, context) = (false, pins, context) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [FoldMachine.fold_cons, step, Bool.false_eq_true, ↓reduceIte] using ih

omit [Fintype D] in
theorem fold_correct (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (xs : List ℕ) (pins : Pins D) (context : Q) :
    resultOption (FoldMachine.fold (step alphabet default oracle) xs (true, pins, context)) =
      (pinSearch alphabet (fun more => oracle (more, context)) xs pins).1 := by
  induction xs generalizing pins with
  | nil => rfl
  | cons x xs ih =>
    rw [FoldMachine.fold_cons]
    simp only [step, ↓reduceIte, update]
    rw [choose_firstSupported]
    cases hs : (firstSupported (fun a => oracle ((x,a)::pins,context)) alphabet).1 with
    | none =>
      simp only [hs, fold_failure, resultOption, Bool.false_eq_true, ↓reduceIte, pinSearch]
    | some a =>
      simp only [hs, pinSearch]
      exact ih ((x,a)::pins)

end ImpDichotomy.Complexity.PinSearchMachine

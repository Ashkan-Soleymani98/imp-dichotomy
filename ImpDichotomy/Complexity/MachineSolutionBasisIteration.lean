import ImpDichotomy.Complexity.MachineOutsideWitness

/-! # Actual polynomial-time greedy iteration over explicit monomial markers

The retained state consists only of a Boolean, selected finite-domain arrays,
and the original input. Every successful array has the explicit declaration
length. Thus a quadratic prefix-size bound suffices on all raw inputs; query
rows and rational elimination intermediates are confined to checked subcalls.
-/

namespace ImpDichotomy.Complexity.SolutionBasisIterationMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra

variable {D : Type} [Fintype D] {k d : ℕ}

abbrev State (D : Type) := Bool × (List (List D) × BinaryInput.Unbounded.InputData)
def stateEncoding : FinEncoding (State D) :=
  ProductMachine.encoding finEncodingBoolBool OutsideKernelScanMachine.encoding

noncomputable def step (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (pair : Unit × State D) : State D :=
  if pair.2.1 then
    let found := OutsideWitnessMachine.find Γ domain label d default decider pair.2.2
    if found.1 then (true, (found.2 :: pair.2.2.1, pair.2.2.2)) else (false, pair.2.2)
  else pair.2

noncomputable def stepComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (step Γ domain label d default decider) := by
  let es := stateEncoding (D := D)
  let ec := OutsideKernelScanMachine.encoding (D := D)
  let ei := ProductMachine.encoding (singletonEncoding Unit) es
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) es
  have hactive := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool ec)
  have hc := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool ec)
  have hselected := MachineComposition.comp hc
    (productFirstTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding)
  have hraw := MachineComposition.comp hc
    (productSecondTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding)
  have hfound := MachineComposition.comp hc (OutsideWitnessMachine.computableInPolyTime Γ domain label d default decider htime)
  have hflag := MachineComposition.comp hfound
    (productFirstTotalComputableInPolyTime finEncodingBoolBool (LabeledPolynomialMachine.valuesEncoding (D := D)))
  have hpoint := MachineComposition.comp hfound
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (LabeledPolynomialMachine.valuesEncoding (D := D)))
  have hone := MachineComposition.comp hpoint (FoldMachine.singletonComputableInPolyTime LabeledPolynomialMachine.valuesEncoding)
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone hselected)
    (FoldMachine.appendComputableInPolyTime LabeledPolynomialMachine.valuesEncoding)
  have ht := constantEncodedComputableInPolyTime ei finEncodingBoolBool true
  have hf := constantEncodedComputableInPolyTime ei finEncodingBoolBool false
  have hyes := fanoutComputableInPolyTime ProductMachine.Symbol.separator ht
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hraw)
  have hno := fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hc
  have hupdate := ConditionalMachine.branchComputableInPolyTime ei es ProductMachine.Symbol.separator hflag hyes hno
  simpa only [step, List.singleton_append] using
    ConditionalMachine.branchComputableInPolyTime ei es ProductMachine.Symbol.separator hactive hupdate hs

theorem valuesEncoding_length (values : List D) :
    ((LabeledPolynomialMachine.valuesEncoding (D := D)).encode values).length = 2*values.length := by
  induction values with
  | nil => rfl
  | cons a values ih =>
    change (FoldMachine.encodeList (singletonEncoding D) (a :: values)).length = _
    rw [FoldMachine.encodeList_cons]
    simp only [List.length_append, List.length_map, List.length_cons]
    change 1 + (((LabeledPolynomialMachine.valuesEncoding (D := D)).encode values).length + 1) = _
    rw [ih]
    omega

omit [Fintype D] in
theorem step_context (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (item : Unit) (state : State D) :
    (step Γ domain label d default decider (item, state)).2.2 = state.2.2 := by
  unfold step
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem step_length (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (item : Unit) (state : State D) :
    ((stateEncoding (D := D)).encode (step Γ domain label d default decider (item, state))).length ≤
      ((stateEncoding (D := D)).encode state).length + (2*state.2.2.1.length+1) := by
  rcases state with ⟨flag, selected, raw⟩
  cases flag
  · simp only [step, Bool.false_eq_true, ↓reduceIte]
    omega
  · cases hf : (OutsideWitnessMachine.find Γ domain label d default decider (selected, raw)).1
    · simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stateEncoding, ProductMachine.encoding_length]
      change 1 + _ + 1 ≤ 1 + _ + 1 + _
      omega
    · have hlen := OutsideWitnessMachine.find_length_of_success Γ domain label d default decider (selected,raw) hf
      dsimp only at hlen
      simp only [step, hf, ↓reduceIte, stateEncoding, OutsideKernelScanMachine.encoding, ProductMachine.encoding_length]
      change 1 + (((OutsideKernelScanMachine.selectedEncoding (D := D)).encode
        ((OutsideWitnessMachine.find Γ domain label d default decider (selected,raw)).2 :: selected)).length +
        (UnboundedParserMachine.inputEncoding.encode raw).length + 1) + 1 ≤ _
      rw [OutsideKernelScanMachine.selectedEncoding]
      simp only [FoldMachine.listEncoding, FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons]
      rw [valuesEncoding_length, hlen]
      change _ ≤ 1 + ((FoldMachine.encodeList (LabeledPolynomialMachine.valuesEncoding (D := D)) selected).length +
        (UnboundedParserMachine.inputEncoding.encode raw).length + 1) + 1 + (2*raw.1.length+1)
      omega

omit [Fintype D] in
theorem fold_context (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (xs : List Unit) (state : State D) :
    (FoldMachine.fold (step Γ domain label d default decider) xs state).2.2 = state.2.2 := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons, ih, step_context]

theorem fold_length (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (xs : List Unit) (state : State D) :
    ((stateEncoding (D := D)).encode (FoldMachine.fold (step Γ domain label d default decider) xs state)).length ≤
      ((stateEncoding (D := D)).encode state).length + xs.length*(2*state.2.2.1.length+1) := by
  induction xs generalizing state with
  | nil => simp
  | cons a xs ih =>
    have hi := ih (step Γ domain label d default decider (a,state))
    have hs := step_length Γ domain label d default decider a state
    rw [step_context] at hi
    rw [FoldMachine.fold_cons]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem declarations_length_le_state (state : State D) :
    state.2.2.1.length ≤ ((stateEncoding (D := D)).encode state).length := by
  have hd := FoldMachine.length_le_encodeList_length PrefixParserMachine.unitEncoding state.2.2.1
  have hr : state.2.2.1.length ≤ (UnboundedParserMachine.inputEncoding.encode state.2.2).length := by
    rw [UnboundedParserMachine.inputEncoding, ProductMachine.encoding_length]
    change _ ≤ (FoldMachine.encodeList PrefixParserMachine.unitEncoding state.2.2.1).length + _ + 1
    omega
  simp only [stateEncoding, OutsideKernelScanMachine.encoding, ProductMachine.encoding_length]
  omega

noncomputable def prefixPolynomial : Polynomial ℕ := 4*(Polynomial.X+1)^2

theorem prefixSizeBound (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding (D := D))
      (step Γ domain label d default decider) prefixPolynomial := by
  intro xs state before after hxs
  let N := ((FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D))).encode (xs,state)).length
  have hlen := fold_length Γ domain label d default decider before state
  have hs : ((stateEncoding (D := D)).encode state).length ≤ N := by
    simp only [N, FoldMachine.inputEncoding, ProductMachine.encoding_length]
    omega
  have hn : state.2.2.1.length ≤ N := (declarations_length_le_state state).trans hs
  have hbefore : before.length ≤ N := by
    have hc := FoldMachine.length_le_encodeList_length (singletonEncoding Unit) before
    have hp : (FoldMachine.encodeList (singletonEncoding Unit) before).length ≤
        (FoldMachine.encodeList (singletonEncoding Unit) xs).length := by
      rw [hxs, FoldMachine.encodeList_append, List.length_append]
      omega
    have hx : (FoldMachine.encodeList (singletonEncoding Unit) xs).length ≤ N := by
      simp only [N, FoldMachine.inputEncoding, ProductMachine.encoding_length]
      change _ ≤ (FoldMachine.encodeList (singletonEncoding Unit) xs).length + _ + 1
      omega
    omega
  have hm : before.length*(2*state.2.2.1.length+1) ≤ N*(2*N+1) := Nat.mul_le_mul hbefore (by omega)
  simp only [prefixPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 4*(N+1)^2
  nlinarith

noncomputable def run (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  (FoldMachine.fold (step Γ domain label d default decider)
    (TaylorNumericalBasisMachine.monomialUnits d raw.1) (true, [], raw)).2.1

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (default : D) (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (OutsideKernelScanMachine.selectedEncoding (D := D))
      (run Γ domain label d default decider) := by
  have hd := MachineComposition.comp
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  have hu := MachineComposition.comp hd (TaylorNumericalBasisMachine.monomialUnitsComputableInPolyTime d)
  have ht := constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding finEncodingBoolBool true
  have he := constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding
    (OutsideKernelScanMachine.selectedEncoding (D := D)) []
  have hi := idComputableInPolyTime UnboundedParserMachine.inputEncoding
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator ht
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hi)
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hu hs)
    (foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D)) (step Γ domain label d default decider)
      (stepComputableInPolyTime Γ domain label d default decider htime) prefixPolynomial
      (prefixSizeBound Γ domain label d default decider))
  have hc := MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool OutsideKernelScanMachine.encoding)
  exact MachineComposition.comp hc
    (productFirstTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding)

end ImpDichotomy.Complexity.SolutionBasisIterationMachine

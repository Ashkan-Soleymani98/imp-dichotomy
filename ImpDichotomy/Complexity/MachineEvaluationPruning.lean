import ImpDichotomy.Complexity.MachineOutsideKernelScan
import ImpDichotomy.Algorithm.EvaluationListPruning

/-! # Actual Gaussian pruning of finite-domain assignment arrays

Every retained point is an original input array. The selected encoded prefix
therefore fits in the original input length, even on ragged raw arrays. All
evaluations and span tests are actual checked rational TM2 computations.
-/

namespace ImpDichotomy.Complexity.EvaluationPruningMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {n d : ℕ}

def stateEncoding : FinEncoding (List (List D) × List Unit) :=
  ProductMachine.encoding OutsideKernelScanMachine.selectedEncoding UnitVectorMachine.columnsEncoding

def evaluateRows (label : D → ℚ) (d : ℕ) (state : List (List D) × List Unit) : List (List RationalCoefficient) :=
  state.1.map (fun values => OutsideKernelScanMachine.evaluate label d (values, state.2))

noncomputable def evaluateRowsComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (stateEncoding (D := D)) RowReductionMachine.encoding (evaluateRows label d) :=
  encodedListMapWithContextComputableInPolyTime LabeledPolynomialMachine.valuesEncoding RationalRowMachine.encoding
    UnitVectorMachine.columnsEncoding (OutsideKernelScanMachine.evaluate label d)
      (OutsideKernelScanMachine.evaluateComputableInPolyTime label d)

def isInSpan (label : D → ℚ) (d : ℕ) (pair : List D × (List (List D) × List Unit)) : Bool :=
  KernelTestMachine.check (evaluateRows label d pair.2, AssignmentEvaluationMachine.evaluate label d (pair.2.2, pair.1))

noncomputable def isInSpanComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding LabeledPolynomialMachine.valuesEncoding (stateEncoding (D := D)))
      finEncodingBoolBool (isInSpan label d) := by
  let ep := LabeledPolynomialMachine.valuesEncoding (D := D)
  let es := stateEncoding (D := D)
  have hp := productFirstTotalComputableInPolyTime ep es
  have hs := productSecondTotalComputableInPolyTime ep es
  have hd := MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnitVectorMachine.columnsEncoding)
  have hr := MachineComposition.comp hs (evaluateRowsComputableInPolyTime label d)
  have hv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hp)
    (AssignmentEvaluationMachine.computableInPolyTime label d)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hv) KernelTestMachine.computableInPolyTime

def step (label : D → ℚ) (d : ℕ) (pair : List D × (List (List D) × List Unit)) : List (List D) × List Unit :=
  if isInSpan label d pair then pair.2 else (pair.1 :: pair.2.1, pair.2.2)

noncomputable def stepComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding LabeledPolynomialMachine.valuesEncoding (stateEncoding (D := D)))
      (stateEncoding (D := D)) (step label d) := by
  let ep := LabeledPolynomialMachine.valuesEncoding (D := D)
  let es := stateEncoding (D := D)
  let ei := ProductMachine.encoding ep es
  have hp := productFirstTotalComputableInPolyTime ep es
  have hs := productSecondTotalComputableInPolyTime ep es
  have hl := MachineComposition.comp hs
    (productFirstTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnitVectorMachine.columnsEncoding)
  have hd := MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := D)) UnitVectorMachine.columnsEncoding)
  have ho := MachineComposition.comp hp (FoldMachine.singletonComputableInPolyTime ep)
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hl)
    (FoldMachine.appendComputableInPolyTime ep)
  have hstate := fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hd
  simpa only [step, List.singleton_append] using
    ConditionalMachine.branchComputableInPolyTime ei es ProductMachine.Symbol.separator (isInSpanComputableInPolyTime label d) hs hstate

theorem step_length (label : D → ℚ) (d : ℕ) (item : List D) (state : List (List D) × List Unit) :
    ((stateEncoding (D := D)).encode (step label d (item,state))).length ≤
      ((stateEncoding (D := D)).encode state).length + (LabeledPolynomialMachine.valuesEncoding.encode item).length + 1 := by
  unfold step
  dsimp only
  split
  · omega
  · simp only [stateEncoding, ProductMachine.encoding_length, OutsideKernelScanMachine.selectedEncoding,
      FoldMachine.listEncoding, FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons]
    omega

theorem fold_length (label : D → ℚ) (d : ℕ) (items : List (List D)) (state : List (List D) × List Unit) :
    ((stateEncoding (D := D)).encode (FoldMachine.fold (step label d) items state)).length ≤
      ((stateEncoding (D := D)).encode state).length + (FoldMachine.encodeList LabeledPolynomialMachine.valuesEncoding items).length := by
  induction items generalizing state with
  | nil => simp
  | cons a items ih =>
    have hi := ih (step label d (a,state))
    have hs := step_length label d a state
    rw [FoldMachine.fold_cons]
    simp only [FoldMachine.encodeList_cons, List.length_append, List.length_map, List.length_cons]
    omega

theorem prefixSizeBound (label : D → ℚ) (d : ℕ) :
    FoldMachine.PrefixSizeBound LabeledPolynomialMachine.valuesEncoding (stateEncoding (D := D)) (step label d) Polynomial.X := by
  intro items state before after hitems
  have hlen := fold_length label d before state
  have hp : (FoldMachine.encodeList LabeledPolynomialMachine.valuesEncoding before).length ≤
      (FoldMachine.encodeList LabeledPolynomialMachine.valuesEncoding items).length := by
    rw [hitems, FoldMachine.encodeList_append, List.length_append]
    omega
  simp only [Polynomial.eval_X, FoldMachine.inputEncoding, ProductMachine.encoding_length]
  change _ ≤ (FoldMachine.encodeList LabeledPolynomialMachine.valuesEncoding items).length +
    ((stateEncoding (D := D)).encode state).length + 1
  omega

def prune (label : D → ℚ) (d : ℕ) (pair : List (List D) × List Unit) : List (List D) :=
  (FoldMachine.fold (step label d) pair.1 ([], pair.2)).1

noncomputable def computableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (stateEncoding (D := D)) (OutsideKernelScanMachine.selectedEncoding (D := D)) (prune label d) := by
  let ep := OutsideKernelScanMachine.selectedEncoding (D := D)
  let ec := UnitVectorMachine.columnsEncoding
  let ei := stateEncoding (D := D)
  have hp := productFirstTotalComputableInPolyTime ep ec
  have hd := productSecondTotalComputableInPolyTime ep ec
  have he := constantEncodedComputableInPolyTime ei ep []
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator he hd
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hs)
    (foldComputableInPolyTime LabeledPolynomialMachine.valuesEncoding ei (step label d) (stepComputableInPolyTime label d)
      Polynomial.X (prefixSizeBound label d))
  exact MachineComposition.comp hf (productFirstTotalComputableInPolyTime ep ec)

theorem evaluateRows_canonical (label : D → ℚ) (selected : List (Fin n → D)) :
    evaluateRows label d (selected.map List.ofFn, List.replicate n ()) =
      (selected.map (finiteMonomialEvaluation d label)).map RationalRowMachine.canonicalRow := by
  simp only [evaluateRows, List.map_map, Function.comp_def, OutsideKernelScanMachine.evaluate]
  apply List.map_congr_left
  intro φ _
  exact AssignmentEvaluationMachine.evaluate_ofFn label φ

theorem isInSpan_canonical (label : D → ℚ) (selected : List (Fin n → D)) (φ : Fin n → D) :
    isInSpan label d (List.ofFn φ, (selected.map List.ofFn, List.replicate n ())) =
      rowSpanCheck (selected.map (finiteMonomialEvaluation d label)) (finiteMonomialEvaluation d label φ) := by
  rw [isInSpan, evaluateRows_canonical, AssignmentEvaluationMachine.evaluate_ofFn, KernelTestMachine.check_canonical]
  rfl

theorem step_canonical (label : D → ℚ) (selected : List (Fin n → D)) (φ : Fin n → D) :
    step label d (List.ofFn φ, (selected.map List.ofFn, List.replicate n ())) =
      ((evaluationPruneStep (finiteMonomialEvaluation d label) selected φ).map List.ofFn, List.replicate n ()) := by
  rw [step, isInSpan_canonical, evaluationPruneStep]
  split <;> rfl

theorem fold_canonical (label : D → ℚ) (items selected : List (Fin n → D)) :
    FoldMachine.fold (step label d) (items.map List.ofFn) (selected.map List.ofFn, List.replicate n ()) =
      ((items.foldl (evaluationPruneStep (finiteMonomialEvaluation d label)) selected).map List.ofFn, List.replicate n ()) := by
  induction items generalizing selected with
  | nil => rfl
  | cons a items ih => rw [List.map_cons, FoldMachine.fold_cons, step_canonical, ih]; rfl

theorem prune_canonical (label : D → ℚ) (items : List (Fin n → D)) :
    prune label d (items.map List.ofFn, List.replicate n ()) =
      (evaluationPrune (finiteMonomialEvaluation d label) items).map List.ofFn := by
  unfold prune
  rw [show ([] : List (List D)) = ([] : List (Fin n → D)).map List.ofFn from rfl, fold_canonical]
  rfl

end ImpDichotomy.Complexity.EvaluationPruningMachine

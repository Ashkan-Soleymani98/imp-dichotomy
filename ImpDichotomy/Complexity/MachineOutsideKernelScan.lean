import ImpDichotomy.Complexity.MachinePinnedRowWitness
import ImpDichotomy.Complexity.MachineAssignmentEvaluation
import ImpDichotomy.Algorithm.OutsideWitness

/-! # Actual kernel-row scan for an evaluation outside a selected span -/

namespace ImpDichotomy.Complexity.OutsideKernelScanMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {k n d : ℕ}

def selectedEncoding : FinEncoding (List (List D)) := FoldMachine.listEncoding LabeledPolynomialMachine.valuesEncoding
def encoding : FinEncoding (List (List D) × BinaryInput.Unbounded.InputData) :=
  ProductMachine.encoding selectedEncoding UnboundedParserMachine.inputEncoding

def evaluate (label : D → ℚ) (d : ℕ) (pair : List D × List Unit) : List RationalCoefficient :=
  AssignmentEvaluationMachine.evaluate label d (pair.2, pair.1)

noncomputable def evaluateComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding LabeledPolynomialMachine.valuesEncoding UnitVectorMachine.columnsEncoding)
      RationalRowMachine.encoding (evaluate label d) := by
  have ha := productFirstTotalComputableInPolyTime (LabeledPolynomialMachine.valuesEncoding (D := D)) UnitVectorMachine.columnsEncoding
  have hd := productSecondTotalComputableInPolyTime (LabeledPolynomialMachine.valuesEncoding (D := D)) UnitVectorMachine.columnsEncoding
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd ha)
    (AssignmentEvaluationMachine.computableInPolyTime label d)

def selectedRows (label : D → ℚ) (d : ℕ) (pair : List (List D) × BinaryInput.Unbounded.InputData) : List (List RationalCoefficient) :=
  pair.1.map (fun values => evaluate label d (values, pair.2.1))

noncomputable def declarationsComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) UnitVectorMachine.columnsEncoding (fun pair => pair.2.1) := by
  have hr := productSecondTotalComputableInPolyTime (selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hd := MachineComposition.comp hr
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
  simpa only [Function.comp_def, id_eq] using MachineComposition.comp hd TaylorBinaryMachine.declarationAdapter

noncomputable def selectedRowsComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D)) RowReductionMachine.encoding (selectedRows label d) := by
  have hs := productFirstTotalComputableInPolyTime (selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs declarationsComputableInPolyTime)
    (encodedListMapWithContextComputableInPolyTime LabeledPolynomialMachine.valuesEncoding RationalRowMachine.encoding
      UnitVectorMachine.columnsEncoding (evaluate label d) (evaluateComputableInPolyTime label d))

def prepareKernel (label : D → ℚ) (d : ℕ) (pair : List (List D) × BinaryInput.Unbounded.InputData) :
    List Unit × List (List RationalCoefficient) :=
  (TaylorNumericalBasisMachine.monomialUnits d pair.2.1, selectedRows label d pair)

noncomputable def prepareKernelComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D)) KernelBasisMachine.encoding (prepareKernel label d) := by
  have hu := MachineComposition.comp (declarationsComputableInPolyTime (D := D)) (TaylorNumericalBasisMachine.monomialUnitsComputableInPolyTime d)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hu (selectedRowsComputableInPolyTime label d)

def kernelRows (label : D → ℚ) (d : ℕ) (pair : List (List D) × BinaryInput.Unbounded.InputData) : List (List RationalCoefficient) :=
  KernelBasisMachine.spanning (prepareKernel label d pair)

noncomputable def kernelRowsComputableInPolyTime (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D)) RowReductionMachine.encoding (kernelRows label d) :=
  MachineComposition.comp (prepareKernelComputableInPolyTime label d) KernelBasisMachine.spanningComputableInPolyTime

noncomputable def testRow (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (pair : PinnedRowWitnessMachine.Context) : Bool :=
  PinnedRowQueryMachine.nonzero Γ domain label d decider (pair.1, ([], pair.2))

noncomputable def testRowComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime PinnedRowWitnessMachine.contextEncoding finEncodingBoolBool (testRow Γ domain label d decider) := by
  have hv := productFirstTotalComputableInPolyTime RationalRowMachine.encoding UnboundedParserMachine.inputEncoding
  have hr := productSecondTotalComputableInPolyTime RationalRowMachine.encoding UnboundedParserMachine.inputEncoding
  have he := constantEncodedComputableInPolyTime PinnedRowWitnessMachine.contextEncoding NumberedPinMachine.pinsEncoding ([] : List (ℕ × D))
  have hp := fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hr)
  exact MachineComposition.comp hp (PinnedRowQueryMachine.computableInPolyTime Γ domain label d decider htime)

def rowAnswerEncoding : FinEncoding (Bool × List RationalCoefficient) := ProductMachine.encoding finEncodingBoolBool RationalRowMachine.encoding

noncomputable def testPayload (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (pair : PinnedRowWitnessMachine.Context) : Bool × List RationalCoefficient :=
  (testRow Γ domain label d decider pair, pair.1)

noncomputable def testPayloadComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime PinnedRowWitnessMachine.contextEncoding rowAnswerEncoding (testPayload Γ domain label d decider) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator (testRowComputableInPolyTime Γ domain label d decider htime)
    (productFirstTotalComputableInPolyTime RationalRowMachine.encoding UnboundedParserMachine.inputEncoding)

noncomputable def scan (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (pair : List (List D) × BinaryInput.Unbounded.InputData) : Bool × List RationalCoefficient :=
  let tests := (kernelRows label d pair).map (fun row => testPayload Γ domain label d decider (row, pair.2))
  let answer := FindFirstMachine.select Prod.fst (false, []) tests
  (answer.1, answer.2.2)

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (encoding (D := D)) rowAnswerEncoding (scan Γ domain label d decider) := by
  have hr := productSecondTotalComputableInPolyTime (selectedEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hk := kernelRowsComputableInPolyTime label d
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hk hr)
    (encodedListMapWithContextComputableInPolyTime RationalRowMachine.encoding rowAnswerEncoding UnboundedParserMachine.inputEncoding
      (testPayload Γ domain label d decider) (testPayloadComputableInPolyTime Γ domain label d decider htime))
  have hs := MachineComposition.comp ht (FindFirstMachine.computableInPolyTime rowAnswerEncoding (false, []) Prod.fst
    (productFirstTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding))
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool rowAnswerEncoding
  have hv := MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingBoolBool rowAnswerEncoding)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  exact MachineComposition.comp hs (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hv)

theorem selectedRows_canonical (label : D → ℚ) (selected : List (Fin n → D))
    (raw : BinaryInput.Unbounded.InputData) (hdecl : raw.1 = List.replicate n ()) :
    selectedRows label d (selected.map List.ofFn, raw) =
      (selected.map (finiteMonomialEvaluation d label)).map RationalRowMachine.canonicalRow := by
  simp only [selectedRows, List.map_map, Function.comp_def, hdecl]
  apply List.map_congr_left
  intro φ _
  exact AssignmentEvaluationMachine.evaluate_ofFn label φ

theorem kernelRows_canonical (label : D → ℚ) (selected : List (Fin n → D))
    (raw : BinaryInput.Unbounded.InputData) (hdecl : raw.1 = List.replicate n ()) :
    kernelRows label d (selected.map List.ofFn, raw) =
      (LinearAlgebra.kernelRows (selected.map (finiteMonomialEvaluation d label))).map RationalRowMachine.canonicalRow := by
  rw [kernelRows, prepareKernel, selectedRows_canonical label selected raw hdecl]
  simp only [hdecl, TaylorNumericalBasisMachine.monomialUnits_replicate]
  exact KernelBasisMachine.spanning_canonical _

end ImpDichotomy.Complexity.OutsideKernelScanMachine

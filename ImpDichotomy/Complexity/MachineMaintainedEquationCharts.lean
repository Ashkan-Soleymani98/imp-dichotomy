import ImpDichotomy.Complexity.MachineInitialLinearCharts
import ImpDichotomy.Complexity.MaintainedMixedCutCorrectness

/-!
# Actual mixed-prime Gaussian charts from a maintained sparse equation store

The equation store is input stack data. Every prime uses its original active
column list from the fixed reference, filters its own stored rows, and runs
the actual prime Gaussian/witness programs. A new cut changes the store;
original CSP constraints never regenerate or overwrite the learned rows.
-/

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary
open IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Rows := List Equation
abbrev Input := Rows×ScopedInstanceMachine.Data (D := D)
def rowsEncoding := FoldMachine.listEncoding equationEncoding
def encoding := ProductMachine.encoding rowsEncoding (ScopedInstanceMachine.encoding (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool MaintainedLinearChartMachine.encoding

noncomputable def data (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) (input : Input (D := D)) : Output :=
  (ActiveLinearCoordinateMachine.columns w hm p input.2,input.1)

noncomputable def dataComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D)) outputEncoding (data w hm p) := by
  have hr := productFirstTotalComputableInPolyTime rowsEncoding (ScopedInstanceMachine.encoding (D := D))
  have href := productSecondTotalComputableInPolyTime rowsEncoding (ScopedInstanceMachine.encoding (D := D))
  have hc := MachineComposition.comp href (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hr

noncomputable def block (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) :
    Input (D := D)→MixedPrimeAffineOutputMachine.Block := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact fun input=>PrimeAffineOutputMachine.output q.val (data w hm q.val input)

noncomputable def blockComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) :
    TM2ComputableInPolyTime (encoding (D := D)) PrimeAffineOutputMachine.taggedEncoding (block w hm q) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact MachineComposition.comp (dataComputableInPolyTime w hm q.val) (PrimeAffineOutputMachine.computableInPolyTime q.val)

noncomputable def blockFunctions (w : (Fin m→D)→D) (hm : 2 ≤ m) :=
  (primePalette w hm).attach.toList.map (block w hm)

noncomputable def blocks (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :=
  EncodedFiniteFamilyMachine.run (blockFunctions w hm) input

noncomputable def blocksComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) MixedPrimeAffineOutputMachine.blocksEncoding (blocks w hm) := by
  have hfs : ∀f∈blockFunctions w hm,Nonempty (TM2ComputableInPolyTime (encoding (D := D)) PrimeAffineOutputMachine.taggedEncoding f) := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    exact ⟨blockComputableInPolyTime w hm q⟩
  exact EncodedFiniteFamilyMachine.computableInPolyTime _ _ ProductMachine.Symbol.separator (blockFunctions w hm)
    (fun f hf=>Classical.choice (hfs f hf))

noncomputable def charts (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) : MaintainedLinearChartMachine.Data :=
  MaintainedLinearChartMachine.fromBlocks (blocks w hm input)

noncomputable def chartsComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) MaintainedLinearChartMachine.encoding (charts w hm) :=
  MachineComposition.comp (blocksComputableInPolyTime w hm) MaintainedLinearChartMachine.fromBlocksComputableInPolyTime

noncomputable def gaussian (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Input (D := D)→Bool := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact fun input=>PrimeSparseMatrixMachine.solve q.val (data w hm q.val input)

noncomputable def gaussianComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (gaussian w hm q) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact MachineComposition.comp (dataComputableInPolyTime w hm q.val) (PrimeSparseMatrixMachine.solveComputableInPolyTime q.val)

noncomputable def gaussianFunctions (w : (Fin m→D)→D) (hm : 2 ≤ m) :=
  (primePalette w hm).attach.toList.map (gaussian w hm)

noncomputable def allGaussian (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) : Bool :=
  EncodedFiniteConjunctionMachine.run (gaussianFunctions w hm) input

noncomputable def allGaussianComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (allGaussian w hm) := by
  have hfs : ∀f∈gaussianFunctions w hm,Nonempty (TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool f) := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    exact ⟨gaussianComputableInPolyTime w hm q⟩
  exact EncodedFiniteConjunctionMachine.computableInPolyTime _ ProductMachine.Symbol.separator (gaussianFunctions w hm)
    (fun f hf=>Classical.choice (hfs f hf))

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) : Bool×MaintainedLinearChartMachine.Data :=
  (LinearEquationTemplateMachine.feasible input.2 && allGaussian w hm input,charts w hm input)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) resultEncoding (run w hm) := by
  have href := productSecondTotalComputableInPolyTime rowsEncoding (ScopedInstanceMachine.encoding (D := D))
  have hf := MachineComposition.comp href LinearEquationTemplateMachine.feasibleComputableInPolyTime
  have hg := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf (allGaussianComputableInPolyTime w hm))
    BooleanListMachine.andComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hg (chartsComputableInPolyTime w hm)

noncomputable def initial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) (raw : ScopedInstanceMachine.Data (D := D)) : Input (D := D) :=
  ((LinearEquationDictionary.program w hm R raw).2.2,raw)

noncomputable def initialComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (encoding (D := D)) (initial w hm R) := by
  have hp := LinearEquationDictionary.programComputableInPolyTime w hm R
  have ht := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool outputEncoding)
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding rowsEncoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hr (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)))

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

import ImpDichotomy.Complexity.EqualityMergeBounds

/-! # A complete actual polynomial-time equality-label program -/

namespace ImpDichotomy.Complexity.EqualityMergeMachine

open Turing Computability MachineComposition

noncomputable def runComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding edgeEncoding labelEncoding) labelEncoding
      (fun pair : List Edge × List ℕ => run pair.1 pair.2) :=
  foldComputableInPolyTime edgeEncoding labelEncoding step stepComputableInPolyTime
    (Polynomial.X * (Polynomial.X + 1)) prefixSizeBound

def inputEncoding : FinEncoding (List Unit × List Edge) :=
  ProductMachine.encoding UnitVectorMachine.columnsEncoding (FoldMachine.listEncoding edgeEncoding)

def labels (pair : List Unit × List Edge) : List ℕ := run pair.2 (UnitVectorMachine.indices pair.1)

noncomputable def computableInPolyTime : TM2ComputableInPolyTime inputEncoding labelEncoding labels := by
  have hc := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (FoldMachine.listEncoding edgeEncoding)
  have he := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (FoldMachine.listEncoding edgeEncoding)
  have hi := MachineComposition.comp hc UnitVectorMachine.indicesComputableInPolyTime
  simpa only [Function.comp_def, labels, inputEncoding] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hi) runComputableInPolyTime

theorem labels_numbered (n : ℕ) (edges : List (Fin n × Fin n)) :
    labels (List.replicate n (), eraseEdges edges) =
      eraseLabels (Reduction.mergeEqualities edges id) := by
  rw [labels, indices_replicate, run_eraseLabels]

end ImpDichotomy.Complexity.EqualityMergeMachine

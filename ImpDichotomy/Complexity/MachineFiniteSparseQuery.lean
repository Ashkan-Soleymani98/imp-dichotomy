import ImpDichotomy.Complexity.MachineIndicatorCoordinates

/-! # Actual sparse-query coordinate-vector construction

This pipeline starts with explicit variable declarations and the sparse
coefficient/factor list. It generates every bounded support and local
assignment in the existing coordinate order, labels finite domain symbols,
and computes the exact canonical rational query vector. All loops and
arithmetic have finite-TM2 polynomial execution certificates. Constructing
the component-equation matrix is a separate remaining stage.
-/

namespace ImpDichotomy.Complexity.FiniteSparseQueryMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k n d : ℕ}

def encoding : FinEncoding (List Unit × List SparseQueryMachine.TermData) :=
  ProductMachine.encoding UnitVectorMachine.columnsEncoding SparseQueryMachine.termsEncoding

def query (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (pair : List Unit × List SparseQueryMachine.TermData) : List RationalCoefficient :=
  SparseQueryMachine.queryLabeledRow label (IndicatorCoordinateMachine.coordinates domain d pair.1,pair.2)

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ) :
    TM2ComputableInPolyTime encoding RationalRowMachine.encoding (query domain label d) := by
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding SparseQueryMachine.termsEncoding
  have ht := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding SparseQueryMachine.termsEncoding
  have hc := MachineComposition.comp hd (IndicatorCoordinateMachine.computableInPolyTime domain d)
  simpa only [Function.comp_def,encoding,query] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ht)
    (SparseQueryMachine.labeledComputableInPolyTime label)

omit [Fintype D] in
theorem query_exact (domain : D ≃ Fin k) (label : D → ℚ) (f : SparsePolynomial (Fin n) d) :
    query domain label d (List.replicate n (),f.terms.map IndexedPolynomialMachine.prepareTerm) =
      RationalRowMachine.canonicalRow (finiteSparseQueryRow domain label f) := by
  rw [query,IndicatorCoordinateMachine.coordinates_replicate,SparseQueryMachine.queryLabeledRow_domainCoordinateArray]

end ImpDichotomy.Complexity.FiniteSparseQueryMachine

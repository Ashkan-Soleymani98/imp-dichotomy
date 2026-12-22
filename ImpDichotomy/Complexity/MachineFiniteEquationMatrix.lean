import ImpDichotomy.Complexity.MachinePairProjectionQueries
import ImpDichotomy.Complexity.MachineComponentRowPlacement

/-! # Actual full component-equation matrix compiler

Explicit declarations generate the actual bounded supports and columns.
Every scope pair runs the actual local pin-query/recipe compiler, and every
recipe is placed across all columns by actual scope equality and binary
lookup. The original CSP context stays on a stack throughout both maps.

The sole computational parameter is an explicit actual polynomial-time
pinned-solver certificate. This transparent intermediate endpoint is not a
claim that the pinned solver or the final P dichotomy has been discharged.
-/

namespace ImpDichotomy.Complexity.FiniteEquationMatrixMachine

open Turing Computability MachineComposition

variable {D Q : Type} [Fintype D] {k : ℕ}

abbrev ScopePair := PairProjectionMachine.ScopePair
abbrev scopeEncoding := FiniteSupportMachine.encoding
abbrev scopePairEncoding := PairProjectionMachine.scopePairEncoding

def blockContextEncoding (eq : FinEncoding Q) : FinEncoding (Q × List IndicatorColumnMachine.Column) :=
  ProductMachine.encoding eq IndicatorColumnMachine.outputEncoding

noncomputable def block (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : ScopePair × (Q × List IndicatorColumnMachine.Column)) : List (List RationalCoefficient) :=
  ComponentPlacementMachine.rows
    (PairProjectionMachine.recipes domain d solver (pair.1,pair.2.1),(pair.1,pair.2.2))

noncomputable def blockComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding scopePairEncoding (blockContextEncoding eq))
      RowReductionMachine.encoding (block domain d solver) := by
  have hs := productFirstTotalComputableInPolyTime scopePairEncoding (blockContextEncoding eq)
  have hc := productSecondTotalComputableInPolyTime scopePairEncoding (blockContextEncoding eq)
  have hq := MachineComposition.comp hc (productFirstTotalComputableInPolyTime eq IndicatorColumnMachine.outputEncoding)
  have hcols := MachineComposition.comp hc (productSecondTotalComputableInPolyTime eq IndicatorColumnMachine.outputEncoding)
  have hlocal := fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hq
  have hr := MachineComposition.comp hlocal (PairProjectionMachine.recipesComputableInPolyTime domain d eq solver hsolver)
  have hplacement := fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hcols
  simpa only [Function.comp_def,block] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hplacement)
    ComponentPlacementMachine.rowsComputableInPolyTime

noncomputable def matrix (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : List Unit × Q) : List (List RationalCoefficient) :=
  let supports := FiniteSupportMachine.fromDeclarations d pair.1
  let columns := IndicatorColumnMachine.columns domain d pair.1
  (supports.product supports).flatMap (fun scopes => block domain d solver (scopes,(pair.2,columns)))

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq)
      RowReductionMachine.encoding (matrix domain d solver) := by
  let es := FoldMachine.listEncoding scopeEncoding
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq
  have hq := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq
  have hs := MachineComposition.comp hd (FiniteSupportMachine.fromDeclarationsComputableInPolyTime d)
  have hsp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hs)
    (ListProductMachine.computableInPolyTime scopeEncoding scopeEncoding)
  have hcols := MachineComposition.comp hd (IndicatorColumnMachine.computableInPolyTime domain d)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hq hcols
  have hinput := fanoutComputableInPolyTime ProductMachine.Symbol.separator hsp hctx
  have hm := encodedListMapWithContextComputableInPolyTime scopePairEncoding RowReductionMachine.encoding
    (blockContextEncoding eq) (block domain d solver) (blockComputableInPolyTime domain d eq solver hsolver)
  simpa only [Function.comp_def,matrix,List.flatMap_def] using MachineComposition.comp
    (MachineComposition.comp hinput hm) (ListFlattenMachine.computableInPolyTime RationalRowMachine.encoding)

end ImpDichotomy.Complexity.FiniteEquationMatrixMachine

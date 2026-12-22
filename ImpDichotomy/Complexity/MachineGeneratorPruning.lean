import ImpDichotomy.Complexity.MachineGeneratorIndicator
import ImpDichotomy.Complexity.MachineGreedyBasis

/-! # Actual indicator-independent pruning on all raw generator arrays

The indicator evaluator has exactly one canonical rational entry per supplied
coordinate even for ragged arrays and arbitrary scopes. Consequently the
genuine Gaussian greedy machine retains at most the number of coordinates
on every raw input. Every retained array is an original input array.
-/

namespace ImpDichotomy.Complexity.GeneratorPruningMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {q : ℕ}

abbrev pointEncoding := GeneratorIndicatorMachine.valuesEncoding (D := D)
abbrev contextEncoding := GeneratorIndicatorMachine.coordinatesEncoding (D := D)
def encoding := ProductMachine.encoding (FoldMachine.listEncoding (pointEncoding (D := D))) (contextEncoding (D := D))

def prune (enumeration : D ≃ Fin q) := GreedyBasisMachine.prune (GeneratorIndicatorMachine.feature enumeration)

noncomputable def computableInPolyTime (enumeration : D ≃ Fin q) :
    TM2ComputableInPolyTime (encoding (D := D)) (FoldMachine.listEncoding (pointEncoding (D := D))) (prune enumeration) :=
  GreedyBasisMachine.computableInPolyTime (pointEncoding (D := D)) (contextEncoding (D := D))
    (GeneratorIndicatorMachine.feature enumeration) (GeneratorIndicatorMachine.computableInPolyTime enumeration)

omit [Fintype D] in
theorem prune_exact (enumeration : D ≃ Fin q) (items : List (List D))
    (coords : List (SparseQueryMachine.DomainCoordinate D)) :
    prune enumeration (items,coords)=evaluationPrune (GeneratorIndicatorMachine.rawColumn enumeration coords) items :=
  GreedyBasisMachine.prune_canonical (GeneratorIndicatorMachine.feature enumeration) coords
    (GeneratorIndicatorMachine.rawColumn enumeration coords)
    (fun values => GeneratorIndicatorMachine.row_rawColumn enumeration coords values) items

omit [Fintype D] in
theorem length_le (enumeration : D ≃ Fin q) (items : List (List D))
    (coords : List (SparseQueryMachine.DomainCoordinate D)) : (prune enumeration (items,coords)).length≤coords.length := by
  rw [prune_exact]
  exact evaluationPrune_length_le _ _

omit [Fintype D] in
theorem mem_source (enumeration : D ≃ Fin q) (items : List (List D))
    (coords : List (SparseQueryMachine.DomainCoordinate D)) (a : List D)
    (ha : a∈prune enumeration (items,coords)) : a∈items := by
  rw [prune_exact] at ha
  exact evaluationPrune_sound (GeneratorIndicatorMachine.rawColumn enumeration coords) {a | a∈items}
    items (fun _ h => h) a ha

end ImpDichotomy.Complexity.GeneratorPruningMachine

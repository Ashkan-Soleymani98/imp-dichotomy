import ImpDichotomy.Complexity.MachineFiniteEquationMatrix
import ImpDichotomy.Complexity.PairProjectionQueryCorrectness
import ImpDichotomy.Complexity.ComponentPlacementCorrectness
import ImpDichotomy.Algorithm.DirectPairEquations

/-! # Literal agreement of the compiled matrix and proved component equations -/

namespace ImpDichotomy.Complexity.FiniteEquationMatrixMachine

open Algorithm Reconstruction LinearAlgebra

variable {D Q : Type} [Fintype D] [DecidableEq D] {n k d : ℕ}

def pairRows (domain : D ≃ Fin k) (oracle : List (Fin n × D) → Bool) (S T : SmallSupport (Fin n) d) :
    List (Row (finiteIndicatorCoordinates (n := n) domain d).length) :=
  let edge := directPairEdge oracle S T
  (numberedBipartiteGraph (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge).representativeList.map
    (fun root => ComponentPlacementMachine.flattenedRow domain S T edge root)

omit [Fintype D] [DecidableEq D] in
theorem directGlobalRows_eq_pairs {Γ : Language D} (domain : D ≃ Fin k) (P : Instance Γ (Fin n))
    (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins) :
    directGlobalRows domain d P oracle horacle =
      (finiteSupports n d).flatMap (fun S => (finiteSupports n d).flatMap (pairRows domain oracle S)) := by
  unfold directGlobalRows finiteAssembledRows finiteEquationCoordinates
  simp only [List.map_flatMap]
  congr 1
  funext S
  congr 1
  funext T
  rw [List.map_ofFn]
  unfold pairRows
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  rfl

omit [Fintype D] [DecidableEq D] in
theorem edgeAt_eq (domain : D ≃ Fin k) (solver : List (ℕ × D) × Q → Bool)
    (oracle : List (Fin n × D) → Bool) (context : Q)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins)
    (S T : SmallSupport (Fin n) d) :
    PairProjectionMachine.edgeAt domain solver S T context =
      reindexedPairEdge (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val)
        (directPairEdge oracle S T) := by
  funext i j
  exact hmatch _

omit [Fintype D] in
theorem block_exact (domain : D ≃ Fin k) (solver : List (ℕ × D) × Q → Bool)
    (oracle : List (Fin n × D) → Bool) (context : Q)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins)
    (S T : SmallSupport (Fin n) d) :
    block domain d solver ((SparseQueryMachine.supportData S.val,SparseQueryMachine.supportData T.val),
      (context,IndicatorColumnMachine.columns domain d (List.replicate n ()))) =
      (pairRows domain oracle S T).map RationalRowMachine.canonicalRow := by
  rw [block,PairProjectionMachine.recipes_exact,edgeAt_eq domain solver oracle context hmatch S T]
  let edge := directPairEdge oracle S T
  have hg : ComponentRecipeMachine.graph (reindexedPairEdge (finiteAssignmentIndex domain S.val)
      (finiteAssignmentIndex domain T.val) edge) =
      numberedBipartiteGraph (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge :=
    (numberedBipartiteGraph_reindex _ _ _).symm
  unfold ComponentRecipeMachine.recipes
  rw [hg]
  simp only [ComponentPlacementMachine.rows,ComponentPlacementMachine.place,pairRows,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro root _
  exact ComponentPlacementMachine.row_exact domain S T edge root

omit [Fintype D] in
theorem matrix_exact {Γ : Language D} (domain : D ≃ Fin k) (P : Instance Γ (Fin n))
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins) :
    matrix domain d solver (List.replicate n (),context) =
      (directGlobalRows domain d P oracle horacle).map RationalRowMachine.canonicalRow := by
  rw [directGlobalRows_eq_pairs]
  unfold matrix
  rw [FiniteSupportMachine.fromDeclarations_replicate]
  simp only [List.product,List.flatMap_map,List.flatMap_assoc,List.map_flatMap,
    List.map_map,Function.comp_def]
  congr 1
  funext S
  congr 1
  funext T
  exact block_exact domain solver oracle context hmatch S T

end ImpDichotomy.Complexity.FiniteEquationMatrixMachine

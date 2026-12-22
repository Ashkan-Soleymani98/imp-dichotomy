import ImpDichotomy.Complexity.ScopedTupleCorrectness
import ImpDichotomy.Complexity.MachinePartitionPropagation
import ImpDichotomy.CSP.FinitePartitionPropagation

/-! # Actual source constraint-edge enumeration

Both scope traversals are explicit list products. Each emitted edge carries
the binary endpoint indices and the actual admissible scoped-table binary
projection. No edge list or projection-cost oracle is an input hypothesis.
-/

namespace ImpDichotomy.Complexity.PartitionEdgeMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D]

def contextEncoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
def entryEncoding := ProductMachine.encoding PairTableMachine.indicesEncoding (contextEncoding (D := D))
def constraintsEncoding := FoldMachine.listEncoding (ScopedTableMachine.constraintEncoding (D := D))
def encoding := ProductMachine.encoding (constraintsEncoding (D := D)) (DomainTableMachine.encoding (D := D))

noncomputable def edge (data : (ℕ × ℕ) × (ScopedTableMachine.ConstraintData (D := D) × List (Finset D))) : PartitionUpdateMachine.Edge (D := D) :=
  (data.1,ScopedTableMachine.binaryProjection (data.2.1,(data.1,data.2.2)))

noncomputable def edgeComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (PartitionUpdateMachine.edgeEncoding (D := D)) edge := by
  have hi := productFirstTotalComputableInPolyTime PairTableMachine.indicesEncoding (contextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime PairTableMachine.indicesEncoding (contextEncoding (D := D))
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hd := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hd)) (ScopedTableMachine.binaryProjectionComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hr

noncomputable def atConstraint (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) :
    List (PartitionUpdateMachine.Edge (D := D)) :=
  (data.1.1.product data.1.1).map (fun xy => edge (xy,data))

noncomputable def atConstraintComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D))
      (PartitionPropagationMachine.edgesEncoding (D := D)) atConstraint := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hs)
    (ListProductMachine.computableInPolyTime finEncodingNatBool finEncodingNatBool)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (idComputableInPolyTime (contextEncoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime PairTableMachine.indicesEncoding (PartitionUpdateMachine.edgeEncoding (D := D))
      (contextEncoding (D := D)) edge edgeComputableInPolyTime)

noncomputable def edges (data : List (ScopedTableMachine.ConstraintData (D := D)) × List (Finset D)) :
    List (PartitionUpdateMachine.Edge (D := D)) := data.1.flatMap (fun c => atConstraint (c,data.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (PartitionPropagationMachine.edgesEncoding (D := D)) edges := by
  have hm := encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
    (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)) atConstraint atConstraintComputableInPolyTime
  simpa only [Function.comp_def,List.flatMap_def,edges] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (PartitionUpdateMachine.edgeEncoding (D := D)))

theorem atConstraint_canonical {n : ℕ} (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c∈P.constraints) :
    atConstraint (ScopedTableMachine.eraseConstraint c,List.ofFn P.domains)=
      ((finiteScopeEnumeration c.scope).flatMap (fun x => (finiteScopeEnumeration c.scope).map
        (fun y => CSP.constraintPartitionEdge P hP c hc x y))).map PartitionUpdateMachine.eraseEdge := by
  simp only [atConstraint,ScopedTableMachine.eraseConstraint,ScopedTableMachine.scopeData,List.product,
    List.flatMap_map,List.map_map,List.map_flatMap,Function.comp_def]
  congr 1
  funext x
  apply List.map_congr_left
  intro y _
  change ((x.val.val,y.val.val),ScopedTableMachine.binaryProjection
    (ScopedTableMachine.eraseConstraint c,((x.val.val,y.val.val),List.ofFn P.domains)))=
      ((x.val.val,y.val.val),c.binaryProjection P.domains x y)
  rw [ScopedTableMachine.binaryProjection_canonical]

theorem edges_canonical {n : ℕ} (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    edges (P.constraints.map ScopedTableMachine.eraseConstraint,List.ofFn P.domains)=
      (CSP.actualPartitionEdges P hP).map PartitionUpdateMachine.eraseEdge := by
  rw [edges,List.flatMap_map,CSP.actualPartitionEdges,List.map_flatMap]
  calc
    _ = (P.constraints.attach.map (fun c => atConstraint (ScopedTableMachine.eraseConstraint c.val,List.ofFn P.domains))).flatten := by
      exact congrArg List.flatten (List.attach_map_val (f := fun c : CSP.ScopedConstraint (Fin n) D =>
        atConstraint (ScopedTableMachine.eraseConstraint c,List.ofFn P.domains))).symm
    _ = _ := by
      simp only [←List.flatMap_def]
      apply List.flatMap_congr
      intro c _
      exact atConstraint_canonical P hP c.val c.property

end ImpDichotomy.Complexity.PartitionEdgeMachine

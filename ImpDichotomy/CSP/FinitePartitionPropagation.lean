import ImpDichotomy.CSP.PartitionPropagation
import ImpDichotomy.Algorithm.FiniteScopeIndices

/-!
# Actual finite constraint-edge enumeration for partition propagation

Sorted scope lists enumerate every ordered pair of variables in every
constraint of a numbered instance. The finite partition-growth loop therefore
consumes actual constraint projections, with no supplied arbitrary edge list.
-/

namespace ImpDichotomy.CSP

open Algorithm

variable {n t : ℕ} {D : Type} [DecidableEq D]

def actualPartitionEdges (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    List (PartitionEdge P.domains) :=
  P.constraints.attach.flatMap (fun c => (finiteScopeEnumeration c.val.scope).flatMap (fun x =>
    (finiteScopeEnumeration c.val.scope).map (fun y => constraintPartitionEdge P hP c.val c.property x y)))

theorem actualPartitionEdges_complete (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (c : ScopedConstraint (Fin n) D) (hc : c ∈ P.constraints) (x y : c.scope) :
    constraintPartitionEdge P hP c hc x y ∈ actualPartitionEdges P hP := by
  apply List.mem_flatMap.mpr
  refine ⟨⟨c, hc⟩, List.mem_attach _ _, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x, finiteScopeEnumeration_complete c.scope x, ?_⟩
  exact List.mem_map.mpr ⟨y, finiteScopeEnumeration_complete c.scope y, rfl⟩

theorem actualPartitionEdges_length (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    (actualPartitionEdges P hP).length = (P.constraints.map (fun c => c.scope.card ^ 2)).sum := by
  simp [actualPartitionEdges, List.length_flatMap, finiteScopeEnumeration_length,
    pow_two]

def stabilizeActualPartitions (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (s : PartitionState P.domains t) : PartitionPropagationResult P.domains t :=
  stabilizePartitions (actualPartitionEdges P hP) s

theorem stabilizeActualPartitions_additions_le (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (s : PartitionState P.domains t) : (stabilizeActualPartitions P hP s).additions ≤ n := by
  simpa [stabilizeActualPartitions] using stabilizePartitions_additions_le (actualPartitionEdges P hP) s

theorem stabilizeActualPartitions_extends (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (s : PartitionState P.domains t) : s.Extends (stabilizeActualPartitions P hP s).state :=
  propagatePartitionState_extends _ _ s

theorem stabilizeActualPartitions_saturated (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (s : PartitionState P.domains t) (c : ScopedConstraint (Fin n) D) (hc : c ∈ P.constraints)
    (x y : c.scope) (F : FinitePartition (P.domains x.val) t)
    (hs : (stabilizeActualPartitions P hP s).state x.val = some F)
    (ht : (stabilizeActualPartitions P hP s).state y.val = none) :
    partitionImagesDisjointCheck F (c.binaryProjection P.domains x y) = false :=
  stabilizePartitions_no_eligible_edge _ s (constraintPartitionEdge P hP c hc x y)
    (actualPartitionEdges_complete P hP c hc x y) F hs ht

end ImpDichotomy.CSP

import ImpDichotomy.Algorithm.ProjectionOracle
import ImpDichotomy.Algorithm.FiniteComponents

/-!
# Executable component equations for local pair projections

Explicit vertex bijections number the two local assignment blocks. A Boolean
edge table determines a numbered bipartite graph, whose least representatives
index signed component equations. Isolated singleton components are retained.
All data constructors are computable; connected-component quotients occur only
in the correctness proof. Machine running time remains a separate obligation.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction
open scoped BigOperators

section NumberedBipartite

variable {A B : Type} {l r : ℕ}

def pairVertexEquiv (left : A ≃ Fin l) (right : B ≃ Fin r) : A ⊕ B ≃ Fin (l + r) :=
  (left.sumCongr right).trans finSumFinEquiv

def booleanBipartiteAdj (edge : A → B → Bool) : A ⊕ B → A ⊕ B → Bool
  | .inl a, .inr b => edge a b
  | .inr b, .inl a => edge a b
  | _, _ => false

def numberedBipartiteGraph (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) : FiniteBoolGraph (l + r) where
  adj u v := booleanBipartiteAdj edge ((pairVertexEquiv left right).symm u)
    ((pairVertexEquiv left right).symm v)
  symmetric := by
    intro u v
    cases hu : (pairVertexEquiv left right).symm u <;>
      cases hv : (pairVertexEquiv left right).symm v <;> rfl
  loopless := by
    intro u
    cases hu : (pairVertexEquiv left right).symm u <;> rfl

def booleanEdgeSet (edge : A → B → Bool) : Set (A × B) := {ab | edge ab.1 ab.2 = true}

def numberedBipartiteIso (left : A ≃ Fin l) (right : B ≃ Fin r) (edge : A → B → Bool) :
    bipartiteGraph (booleanEdgeSet edge) ≃g (numberedBipartiteGraph left right edge).graph := {
  toEquiv := pairVertexEquiv left right
  map_rel_iff' := by
    intro x y
    change booleanBipartiteAdj edge
      ((pairVertexEquiv left right).symm ((pairVertexEquiv left right) x))
      ((pairVertexEquiv left right).symm ((pairVertexEquiv left right) y)) = true ↔ _
    simp only [Equiv.symm_apply_apply]
    cases x <;> cases y <;> simp [booleanBipartiteAdj, bipartiteGraph, booleanEdgeSet]
}

theorem numberedBipartite_reach_component (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root : Fin (l + r)) (x : A ⊕ B) :
    (numberedBipartiteGraph left right edge).reachable root ((pairVertexEquiv left right) x) = true ↔
      (bipartiteGraph (booleanEdgeSet edge)).connectedComponentMk x =
        (bipartiteGraph (booleanEdgeSet edge)).connectedComponentMk
          ((pairVertexEquiv left right).symm root) := by
  rw [FiniteBoolGraph.reachable_iff, SimpleGraph.ConnectedComponent.eq]
  have h := (numberedBipartiteIso left right edge).reachable_iff
    (u := (pairVertexEquiv left right).symm root) (v := x)
  change ((numberedBipartiteGraph left right edge).graph.Reachable
    ((pairVertexEquiv left right) ((pairVertexEquiv left right).symm root))
    ((pairVertexEquiv left right) x) ↔
    (bipartiteGraph (booleanEdgeSet edge)).Reachable ((pairVertexEquiv left right).symm root) x) at h
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (SimpleGraph.reachable_comm)

def pairVertexCoordinate (x : A ⊕ B) : ((A → ℚ) × (B → ℚ)) →ₗ[ℚ] ℚ :=
  match x with
  | .inl a => (LinearMap.proj a).comp (LinearMap.fst ℚ (A → ℚ) (B → ℚ))
  | .inr b => (LinearMap.proj b).comp (LinearMap.snd ℚ (A → ℚ) (B → ℚ))

def pairNegativeSide (left : A ≃ Fin l) (right : B ≃ Fin r) (v : Fin (l + r)) : Bool :=
  match (pairVertexEquiv left right).symm v with
  | .inl _ => false
  | .inr _ => true

def executableComponentCoefficient (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root v : Fin (l + r)) : ℚ :=
  (numberedBipartiteGraph left right edge).signedComponentCoefficient
    (pairNegativeSide left right) root v

theorem executableComponentCoefficient_values (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root v : Fin (l + r)) :
    executableComponentCoefficient left right edge root v = -1 ∨
      executableComponentCoefficient left right edge root v = 0 ∨
      executableComponentCoefficient left right edge root v = 1 :=
  FiniteBoolGraph.signedComponentCoefficient_values _ _ _ _

def executableComponentRow (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root : Fin (l + r)) : ((A → ℚ) × (B → ℚ)) →ₗ[ℚ] ℚ :=
  ∑ v : Fin (l + r), executableComponentCoefficient left right edge root v •
    pairVertexCoordinate ((pairVertexEquiv left right).symm v)

def executablePairRowCount (left : A ≃ Fin l) (right : B ≃ Fin r) (edge : A → B → Bool) : ℕ :=
  (numberedBipartiteGraph left right edge).representativeList.length

def executableBipartiteEquations (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) :
    ((A → ℚ) × (B → ℚ)) →ₗ[ℚ] (Fin (executablePairRowCount left right edge) → ℚ) :=
  LinearMap.pi (fun i => executableComponentRow left right edge
    ((numberedBipartiteGraph left right edge).representativeList.get i))

theorem executablePairRowCount_le (left : A ≃ Fin l) (right : B ≃ Fin r) (edge : A → B → Bool) :
    executablePairRowCount left right edge ≤ l + r := FiniteBoolGraph.representativeList_length_le _

variable [Fintype A] [Fintype B]

theorem executableComponentRow_apply (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root : Fin (l + r)) (w : (A → ℚ) × (B → ℚ)) :
    executableComponentRow left right edge root w =
      componentSumMap (bipartiteGraph (booleanEdgeSet edge))
        ((bipartiteGraph (booleanEdgeSet edge)).connectedComponentMk
          ((pairVertexEquiv left right).symm root)) (signedCoordinates w) := by
  classical
  rw [componentSumMap_eq_sum_ite]
  simp only [executableComponentRow, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← (pairVertexEquiv left right).sum_comp]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Equiv.symm_apply_apply]
  rw [← numberedBipartite_reach_component left right edge root x]
  cases x <;> simp [executableComponentCoefficient, FiniteBoolGraph.signedComponentCoefficient,
    pairNegativeSide, pairVertexCoordinate, signedCoordinates]

theorem executableBipartiteEquations_eq_zero_iff (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (w : (A → ℚ) × (B → ℚ)) :
    executableBipartiteEquations left right edge w = 0 ↔ w ∈ bipartiteEdgeSpan (booleanEdgeSet edge) := by
  classical
  have hcriterion : w ∈ bipartiteEdgeSpan (booleanEdgeSet edge) ↔
      ∀ C : (bipartiteGraph (booleanEdgeSet edge)).ConnectedComponent,
        componentSumMap (bipartiteGraph (booleanEdgeSet edge)) C (signedCoordinates w) = 0 := by
    rw [mem_bipartiteEdgeSpan_iff_component_balance]
    simp only [componentSumMap_signedCoordinates, sub_eq_zero]
  rw [hcriterion]
  constructor
  · intro h C
    refine C.ind (fun x => ?_)
    let G := numberedBipartiteGraph left right edge
    let v := (pairVertexEquiv left right) x
    let root := G.representative v
    have hmem : root ∈ G.representativeList :=
      (G.mem_representativeList root).mpr (G.representative_mem v)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hrow := congrFun h i
    change executableComponentRow left right edge (G.representativeList.get i) w = 0 at hrow
    rw [hi, executableComponentRow_apply] at hrow
    have hcomponent := (numberedBipartite_reach_component left right edge root x).mp
      (G.reachable_symm (G.representative_reachable v))
    rw [← hcomponent] at hrow
    exact hrow
  · intro h
    funext i
    change executableComponentRow left right edge _ w = 0
    rw [executableComponentRow_apply]
    exact h _

theorem ker_executableBipartiteEquations (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) :
    LinearMap.ker (executableBipartiteEquations left right edge) =
      bipartiteEdgeSpan (booleanEdgeSet edge) := by
  ext w
  exact executableBipartiteEquations_eq_zero_iff left right edge w

theorem executableBipartiteEquations_isolated_left (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (w : (A → ℚ) × (B → ℚ))
    (h : executableBipartiteEquations left right edge w = 0) (a : A)
    (hiso : ∀ b, edge a b = false) : w.1 a = 0 := by
  have hspace := (executableBipartiteEquations_eq_zero_iff left right edge w).mp h
  apply ((mem_bipartiteEdgeSpan_iff (booleanEdgeSet edge) w).mp hspace).1 a
  intro b hb
  change edge a b = true at hb
  rw [hiso b] at hb
  contradiction

theorem executableBipartiteEquations_isolated_right (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (w : (A → ℚ) × (B → ℚ))
    (h : executableBipartiteEquations left right edge w = 0) (b : B)
    (hiso : ∀ a, edge a b = false) : w.2 b = 0 := by
  have hspace := (executableBipartiteEquations_eq_zero_iff left right edge w).mp h
  apply ((mem_bipartiteEdgeSpan_iff (booleanEdgeSet edge) w).mp hspace).2.1 b
  intro a hb
  change edge a b = true at hb
  rw [hiso a] at hb
  contradiction

end NumberedBipartite

section LocalPairs

variable {X D : Type} [Fintype D] [DecidableEq D]

/-- All finite numberings are explicit inputs. No quotient component ordering
or `Fintype.equivFin` is used by the equation constructor. -/
structure PairEquationIndices (X D : Type) [Fintype D] (d : ℕ) where
  scopeIndex : (S : SmallSupport X d) → S.val ≃ Fin S.val.card
  assignmentIndex : (S : SmallSupport X d) → (S.val → D) ≃ Fin (Fintype.card D ^ S.val.card)

def projectionPairEdge (alphabet : List D) (oracle : List (X × D) → Bool)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d) :
    (S.val → D) → (T.val → D) → Bool :=
  let edges := (pairEdgeTable alphabet oracle S.val T.val (indices.scopeIndex S) (indices.scopeIndex T)).entries
  fun a b => decide ((a, b) ∈ edges)

theorem booleanEdgeSet_projectionPairEdge {Γ : Language D} (P : Instance Γ X)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d) :
    booleanEdgeSet (projectionPairEdge alphabet oracle indices S T) = pairEdges d P.Solutions S T := by
  ext ab
  rcases ab with ⟨a, b⟩
  change decide ((a, b) ∈ (pairEdgeTable alphabet oracle S.val T.val
    (indices.scopeIndex S) (indices.scopeIndex T)).entries) = true ↔ _
  rw [decide_eq_true_eq, mem_pairEdgeTable alphabet hall, pairEdgeCheck_correct P oracle horacle]

def projectionPairRowCount (alphabet : List D) (oracle : List (X × D) → Bool)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d) : ℕ :=
  executablePairRowCount (indices.assignmentIndex S) (indices.assignmentIndex T)
    (projectionPairEdge alphabet oracle indices S T)

def projectionPairEquations (alphabet : List D) (oracle : List (X × D) → Bool)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d) :
    (IndicatorBlock D S × IndicatorBlock D T) →ₗ[ℚ]
      (Fin (projectionPairRowCount alphabet oracle indices S T) → ℚ) :=
  executableBipartiteEquations (indices.assignmentIndex S) (indices.assignmentIndex T)
    (projectionPairEdge alphabet oracle indices S T)

theorem projectionPairRowCount_le (alphabet : List D) (oracle : List (X × D) → Bool)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d) :
    projectionPairRowCount alphabet oracle indices S T ≤
      Fintype.card D ^ S.val.card + Fintype.card D ^ T.val.card :=
  executablePairRowCount_le _ _ _

theorem projectionPairEquations_eq_zero_iff {Γ : Language D} (P : Instance Γ X)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d)
    (v : IndicatorBlock D S × IndicatorBlock D T) :
    projectionPairEquations alphabet oracle indices S T v = 0 ↔ v ∈ pairSpace d P.Solutions S T := by
  classical
  have h := executableBipartiteEquations_eq_zero_iff (indices.assignmentIndex S)
    (indices.assignmentIndex T) (projectionPairEdge alphabet oracle indices S T) v
  rw [booleanEdgeSet_projectionPairEdge P alphabet hall oracle horacle,
    ← pairSpace_eq_bipartiteEdgeSpan] at h
  exact h

theorem ker_projectionPairEquations {Γ : Language D} (P : Instance Γ X)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    {d : ℕ} (indices : PairEquationIndices X D d) (S T : SmallSupport X d) :
    LinearMap.ker (projectionPairEquations alphabet oracle indices S T) = pairSpace d P.Solutions S T := by
  ext v
  exact projectionPairEquations_eq_zero_iff P alphabet hall oracle horacle indices S T v

/-- A computable local-equation data adapter from actual pinned-CSP queries.
Every component is present, including isolated singleton components. -/
def executableLocalEquationData {Γ : Language D} (d : ℕ) (P : Instance Γ X)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (indices : PairEquationIndices X D d) : LocalEquationData d P.Solutions := {
  rowCount := projectionPairRowCount alphabet oracle indices
  equations := projectionPairEquations alphabet oracle indices
  correct := projectionPairEquations_eq_zero_iff P alphabet hall oracle horacle indices
}

theorem executableLocalEquationData_rowCount_le {Γ : Language D} (d : ℕ) (P : Instance Γ X)
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (indices : PairEquationIndices X D d) (S T : SmallSupport X d) :
    (executableLocalEquationData d P alphabet hall oracle horacle indices).rowCount S T ≤
      Fintype.card D ^ S.val.card + Fintype.card D ^ T.val.card :=
  projectionPairRowCount_le alphabet oracle indices S T

end LocalPairs

end ImpDichotomy.Algorithm

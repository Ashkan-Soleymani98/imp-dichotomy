import ImpDichotomy.Algorithm.BipartiteSpan
import ImpDichotomy.Algorithm.LinearSystem
import ImpDichotomy.Reconstruction.CyclicIdentities

/-!
# Explicit component equations for indicator projections

Each pair graph records restrictions occurring together in an actual tuple.
Its component-balance equations describe the pair projection exactly. Stacking
these equations therefore gives the global indicator span as a kernel, without
using quotient bases or assuming an unproved graph characterization.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction
open scoped BigOperators Classical

variable {X D : Type} [Fintype X] [Fintype D]

/-- Edges of the pair graph are pairs of restrictions occurring together in a
complete tuple of `R`. -/
def pairEdges (d : ℕ) (R : Set (X → D)) (S T : SmallSupport X d) :
    Set ((S.val → D) × (T.val → D)) :=
  {ab | ∃ φ ∈ R, (fun x : S.val => φ x.val) = ab.1 ∧
    (fun x : T.val => φ x.val) = ab.2}

omit [Fintype X] [Fintype D] in
theorem indicator_block_eq_delta (d : ℕ) (φ : X → D) (S : SmallSupport X d) :
    indicator d φ S = delta (fun x : S.val => φ x.val) := by
  funext a
  simp [indicator, delta, Pi.single_apply]

omit [Fintype X] [Fintype D] in
/-- The actual two-block projected span is exactly the associated bipartite
edge span. -/
theorem pairSpace_eq_bipartiteEdgeSpan (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) :
    pairSpace d R S T = bipartiteEdgeSpan (pairEdges d R S T) := by
  classical
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨_, _, ⟨φ, hφ, rfl, rfl⟩,
      Prod.ext (indicator_block_eq_delta d φ S).symm
        (indicator_block_eq_delta d φ T).symm⟩
  · rintro ⟨a, b, ⟨φ, hφ, ha, hb⟩, rfl⟩
    refine ⟨φ, hφ, Prod.ext ?_ ?_⟩
    · exact (indicator_block_eq_delta d φ S).trans (congrArg delta ha)
    · exact (indicator_block_eq_delta d φ T).trans (congrArg delta hb)

omit [Fintype X] [Fintype D] in
theorem pairEdges_left_nonisolated_iff (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (a : S.val → D) :
    (∃ b : T.val → D, (a, b) ∈ pairEdges d R S T) ↔
      a ∈ relationProjection S.val R := by
  constructor
  · rintro ⟨b, φ, hφ, ha, hb⟩
    exact ⟨φ, hφ, ha⟩
  · rintro ⟨φ, hφ, ha⟩
    exact ⟨(fun x : T.val => φ x.val), φ, hφ, ha, rfl⟩

omit [Fintype X] [Fintype D] in
theorem pairEdges_right_nonisolated_iff (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (b : T.val → D) :
    (∃ a : S.val → D, (a, b) ∈ pairEdges d R S T) ↔
      b ∈ relationProjection T.val R := by
  constructor
  · rintro ⟨a, φ, hφ, ha, hb⟩
    exact ⟨φ, hφ, hb⟩
  · rintro ⟨φ, hφ, hb⟩
    exact ⟨(fun x : S.val => φ x.val), φ, hφ, rfl, hb⟩

omit [Fintype X] [Fintype D] in
theorem pairEdges_left_isolated_iff (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (a : S.val → D) :
    (∀ b : T.val → D, (a, b) ∉ pairEdges d R S T) ↔
      a ∉ relationProjection S.val R := by
  simpa only [not_exists] using
    not_congr (pairEdges_left_nonisolated_iff d R S T a)

omit [Fintype X] [Fintype D] in
theorem pairEdges_right_isolated_iff (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (b : T.val → D) :
    (∀ a : S.val → D, (a, b) ∉ pairEdges d R S T) ↔
      b ∉ relationProjection T.val R := by
  simpa only [not_exists] using
    not_congr (pairEdges_right_nonisolated_iff d R S T b)

omit [Fintype X] in
theorem mem_pairSpace_iff_component_balance (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (v : IndicatorBlock D S × IndicatorBlock D T) :
    v ∈ pairSpace d R S T ↔
      ∀ C : (bipartiteGraph (pairEdges d R S T)).ConnectedComponent,
        leftComponentSum (pairEdges d R S T) C v.1 =
          rightComponentSum (pairEdges d R S T) C v.2 := by
  rw [pairSpace_eq_bipartiteEdgeSpan]
  exact mem_bipartiteEdgeSpan_iff_component_balance _ _

omit [Fintype X] in
/-- The explicit equations of Section 4.2 for a pair of indicator blocks:
unrealized assignments have zero coordinates and each nontrivial component
has equal left and right totals. -/
theorem mem_pairSpace_iff_explicit_equations (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (v : IndicatorBlock D S × IndicatorBlock D T) :
    v ∈ pairSpace d R S T ↔
      (∀ a : S.val → D, a ∉ relationProjection S.val R → v.1 a = 0) ∧
      (∀ b : T.val → D, b ∉ relationProjection T.val R → v.2 b = 0) ∧
      ∀ C : (bipartiteGraph (pairEdges d R S T)).ConnectedComponent,
        ComponentHasEdge (pairEdges d R S T) C →
          leftComponentSum (pairEdges d R S T) C v.1 =
            rightComponentSum (pairEdges d R S T) C v.2 := by
  rw [pairSpace_eq_bipartiteEdgeSpan, mem_bipartiteEdgeSpan_iff]
  simp only [pairEdges_left_isolated_iff, pairEdges_right_isolated_iff]

/-- The full component equation system for two blocks, with isolated
components included as their single-coordinate equations. -/
noncomputable def pairComponentSystem (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) :
    (IndicatorBlock D S × IndicatorBlock D T) →ₗ[ℚ]
      ((bipartiteGraph (pairEdges d R S T)).ConnectedComponent → ℚ) :=
  LinearMap.pi (fun C =>
    (componentSumMap (bipartiteGraph (pairEdges d R S T)) C).comp
      signedCoordinates.toLinearMap)

omit [Fintype X] in
theorem pairComponentSystem_apply (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (v : IndicatorBlock D S × IndicatorBlock D T)
    (C : (bipartiteGraph (pairEdges d R S T)).ConnectedComponent) :
    pairComponentSystem d R S T v C =
      leftComponentSum (pairEdges d R S T) C v.1 -
        rightComponentSum (pairEdges d R S T) C v.2 := by
  exact componentSumMap_signedCoordinates _ _ _

omit [Fintype X] in
theorem pairComponentSystem_eq_zero_iff (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (v : IndicatorBlock D S × IndicatorBlock D T) :
    pairComponentSystem d R S T v = 0 ↔ v ∈ pairSpace d R S T := by
  rw [mem_pairSpace_iff_component_balance]
  simp only [funext_iff, Pi.zero_apply, pairComponentSystem_apply, sub_eq_zero]

/-- Coefficients of a component equation in the left/right coordinate basis. -/
noncomputable def componentCoefficient {A B : Type} (E : Set (A × B))
    (C : (bipartiteGraph E).ConnectedComponent) : A ⊕ B → ℚ
  | .inl a => if (bipartiteGraph E).connectedComponentMk (.inl a) = C then 1 else 0
  | .inr b => if (bipartiteGraph E).connectedComponentMk (.inr b) = C then -1 else 0

theorem componentCoefficient_values {A B : Type} (E : Set (A × B))
    (C : (bipartiteGraph E).ConnectedComponent) (x : A ⊕ B) :
    componentCoefficient E C x = -1 ∨ componentCoefficient E C x = 0 ∨
      componentCoefficient E C x = 1 := by
  cases x <;> simp only [componentCoefficient] <;> split_ifs <;> norm_num

theorem component_balance_eq_sum_coefficients {A B : Type} [Fintype A] [Fintype B]
    (E : Set (A × B)) (C : (bipartiteGraph E).ConnectedComponent)
    (u : A → ℚ) (v : B → ℚ) :
    leftComponentSum E C u - rightComponentSum E C v =
      ∑ x : A ⊕ B, componentCoefficient E C x * Sum.elim u v x := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [leftComponentSum, rightComponentSum, componentCoefficient,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, neg_one_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> simp

omit [Fintype X] in
/-- Each explicit pair-system row is a dot product with coefficients in
`{-1, 0, 1}`, by `componentCoefficient_values`. -/
theorem pairComponentSystem_eq_sum_coefficients (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) (v : IndicatorBlock D S × IndicatorBlock D T)
    (C : (bipartiteGraph (pairEdges d R S T)).ConnectedComponent) :
    pairComponentSystem d R S T v C =
      ∑ x : (S.val → D) ⊕ (T.val → D),
        componentCoefficient (pairEdges d R S T) C x * Sum.elim v.1 v.2 x := by
  rw [pairComponentSystem_apply]
  exact component_balance_eq_sum_coefficients _ _ _ _

/-- An explicit component-based constructor for the paper's local systems.
Finite row indices merely enumerate components; the row functionals are the
component sums above, rather than quotient-space basis coordinates. -/
noncomputable def explicitLocalEquationData (d : ℕ) (R : Set (X → D)) :
    LocalEquationData d R := by
  classical
  let C (S T : SmallSupport X d) :=
    (bipartiteGraph (pairEdges d R S T)).ConnectedComponent
  letI : ∀ S T : SmallSupport X d, Fintype (C S T) :=
    fun S T => Fintype.ofFinite _
  refine {
    rowCount := fun S T => Fintype.card (C S T)
    equations := fun S T => LinearMap.pi (fun i : Fin (Fintype.card (C S T)) =>
      (LinearMap.proj ((Fintype.equivFin (C S T)).symm i)).comp
        (pairComponentSystem d R S T))
    correct := ?_
  }
  intro S T v
  change (fun i : Fin (Fintype.card (C S T)) =>
    pairComponentSystem d R S T v ((Fintype.equivFin (C S T)).symm i)) = 0 ↔ _
  rw [← pairComponentSystem_eq_zero_iff]
  constructor
  · intro h
    funext c
    have hh := congrFun h (Fintype.equivFin (C S T) c)
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using hh
  · intro h
    funext i
    exact congrFun h ((Fintype.equivFin (C S T)).symm i)

/-- Quotienting the vertices by reachability cannot increase their number. -/
theorem connectedComponent_card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
  apply Fintype.card_le_of_surjective G.connectedComponentMk
  intro C
  exact C.ind (fun v => ⟨v, rfl⟩)

/-- Each pair system has at most one component equation per graph vertex. -/
theorem explicitLocalEquationData_rowCount_le (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) :
    (explicitLocalEquationData d R).rowCount S T ≤
      Fintype.card (S.val → D) + Fintype.card (T.val → D) := by
  classical
  let C := (bipartiteGraph (pairEdges d R S T)).ConnectedComponent
  letI : Fintype C := Fintype.ofFinite _
  have h := connectedComponent_card_le (bipartiteGraph (pairEdges d R S T))
  simpa only [explicitLocalEquationData, Fintype.card_sum] using h

/-- The assembled explicit component system has precisely the indicator span
as its kernel. This is Claim 4.2 using actual component equations. -/
theorem ker_explicitIndicatorSystem {p : ℕ} [Fact p.Prime]
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t) (hidem : IsIdempotent t)
    (R : Set (X → D)) (hR : PreservesRelation t R) :
    LinearMap.ker (assembledSystem (explicitLocalEquationData d R)) = indicatorSpan d R := by
  exact ker_assembledSystem d (zmodOperation t)
    (zmodOperation_isTranslationCyclic t hcyc) (zmodOperation_idempotent t hidem)
    R (zmodOperation_preservesRelation t R hR) (explicitLocalEquationData d R)

end ImpDichotomy.Algorithm

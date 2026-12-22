import ImpDichotomy.Separation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Bipartite edge spans

The graph incidence identities in Mathlib do not yet supply the component
description of the image required here. We prove it by linear separation:
a functional annihilating edge differences is constant on each component.
-/

namespace ImpDichotomy.Algorithm

open scoped BigOperators Classical

/-- The standard rational coordinate vector, with equality decisions internal. -/
noncomputable def delta {V : Type} (a : V) : V → ℚ :=
  fun v => if v = a then 1 else 0

theorem delta_eq_single {V : Type} (a : V) : delta a = (Pi.single a (1 : ℚ) : V → ℚ) := by
  funext v
  simp [delta, Pi.single_apply]

section GraphDifferences

variable {V : Type} [Fintype V]

noncomputable def edgeDifferenceSpan (G : SimpleGraph V) : Submodule ℚ (V → ℚ) := by
  classical
  exact Submodule.span ℚ {w | ∃ a b : V, G.Adj a b ∧
    delta a - delta b = w}

noncomputable def componentSumMap (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (V → ℚ) →ₗ[ℚ] ℚ := by
  classical
  exact ∑ v : {v : V // G.connectedComponentMk v = C}, LinearMap.proj v.val

theorem componentSumMap_apply (G : SimpleGraph V) (C : G.ConnectedComponent) (w : V → ℚ) :
    componentSumMap G C w = ∑ v : {v : V // G.connectedComponentMk v = C}, w v.val := by
  classical
  simp only [componentSumMap, LinearMap.sum_apply, LinearMap.proj_apply]

theorem componentSumMap_eq_sum_ite (G : SimpleGraph V) (C : G.ConnectedComponent)
    (w : V → ℚ) :
    componentSumMap G C w = ∑ v : V, if G.connectedComponentMk v = C then w v else 0 := by
  classical
  rw [componentSumMap_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v => G.connectedComponentMk v = C))
    (fun v => by simp) w]
  exact Finset.sum_filter _ _

theorem componentSumMap_single (G : SimpleGraph V) (C : G.ConnectedComponent) (a : V) :
    componentSumMap G C (delta a) =
      if G.connectedComponentMk a = C then 1 else 0 := by
  classical
  rw [componentSumMap_eq_sum_ite]
  rw [Finset.sum_eq_single a]
  · simp [delta]
  · intro b hb hba
    simp [delta, hba]
  · intro ha
    simp at ha

/-- An isolated vertex forms a singleton connected component. -/
theorem componentSumMap_isolated (G : SimpleGraph V) (a : V)
    (hiso : ∀ b : V, ¬ G.Adj a b) (w : V → ℚ) :
    componentSumMap G (G.connectedComponentMk a) w = w a := by
  classical
  have hsingleton (b : V) (hb : G.connectedComponentMk b = G.connectedComponentMk a) :
      b = a := by
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hb.symm
    cases walk with
    | nil => rfl
    | cons h _ => exact False.elim (hiso _ h)
  rw [componentSumMap_eq_sum_ite, Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    have hcomp : G.connectedComponentMk b ≠ G.connectedComponentMk a :=
      fun h => hba (hsingleton b h)
    simp only [hcomp, if_false]
  · intro ha
    simp at ha

/-- The signed edge-difference span of an arbitrary finite graph is exactly
the space of vectors whose sum on each connected component is zero. -/
theorem mem_edgeDifferenceSpan_iff (G : SimpleGraph V) (w : V → ℚ) :
    w ∈ edgeDifferenceSpan G ↔ ∀ C : G.ConnectedComponent, componentSumMap G C w = 0 := by
  classical
  constructor
  · intro hw C
    have hle : edgeDifferenceSpan G ≤ LinearMap.ker (componentSumMap G C) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, b, hab, rfl⟩
      change componentSumMap G C (delta a - delta b) = 0
      rw [map_sub, componentSumMap_single, componentSumMap_single,
        SimpleGraph.ConnectedComponent.sound hab.reachable, sub_self]
    exact hle hw
  · intro hw
    by_contra hnot
    obtain ⟨ℓ, hzero, hwone⟩ := LinearMap.exists_extend_of_notMem
      (0 : edgeDifferenceSpan G →ₗ[ℚ] ℚ) hnot 1
    have hkill (v : V → ℚ) (hv : v ∈ edgeDifferenceSpan G) : ℓ v = 0 := by
      have h := congrArg (fun f : edgeDifferenceSpan G →ₗ[ℚ] ℚ => f ⟨v, hv⟩) hzero
      simpa using h
    have hadj (a b : V) (hab : G.Adj a b) :
        ℓ (delta a) = ℓ (delta b) := by
      have h := hkill (delta a - delta b)
        (Submodule.subset_span ⟨a, b, hab, rfl⟩)
      exact sub_eq_zero.mp (by simpa only [map_sub] using h)
    have hreach (a b : V) (hab : G.Reachable a b) :
        ℓ (delta a) = ℓ (delta b) := by
      obtain ⟨walk⟩ := hab
      induction walk with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    let f : G.ConnectedComponent → ℚ :=
      Quot.lift (fun a : V => ℓ (delta a)) hreach
    letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hvalue : ℓ w = 0 := by
      calc
        ℓ w = ∑ v : V, f (G.connectedComponentMk v) * w v := by
          change ℓ w = ∑ v : V, ℓ (delta v) * w v
          simpa only [delta_eq_single] using linearFunctional_eq_sum ℓ w
        _ = ∑ C : G.ConnectedComponent,
            ∑ v : {v : V // G.connectedComponentMk v = C},
              f (G.connectedComponentMk v.val) * w v.val :=
          (Fintype.sum_fiberwise G.connectedComponentMk _).symm
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro C hC
          calc
            (∑ v : {v : V // G.connectedComponentMk v = C},
                f (G.connectedComponentMk v.val) * w v.val) =
                ∑ v : {v : V // G.connectedComponentMk v = C}, f C * w v.val := by
              apply Finset.sum_congr rfl
              intro v hv
              rw [v.property]
            _ = f C * componentSumMap G C w := by
              rw [componentSumMap_apply, Finset.mul_sum]
            _ = 0 := by rw [hw C, mul_zero]
    exact one_ne_zero (hwone.symm.trans hvalue)

end GraphDifferences

section Bipartite

variable {A B : Type} [Fintype A] [Fintype B]

/-- The graph associated with a finite bipartite edge relation. -/
def bipartiteGraph (E : Set (A × B)) : SimpleGraph (A ⊕ B) where
  Adj x y := match x, y with
    | .inl a, .inr b => (a, b) ∈ E
    | .inr b, .inl a => (a, b) ∈ E
    | _, _ => False
  symm := by
    intro x y
    cases x <;> cases y <;> simp
  loopless := by intro x; cases x <;> simp

noncomputable def bipartiteEdgeSpan (E : Set (A × B)) :
    Submodule ℚ ((A → ℚ) × (B → ℚ)) := by
  classical
  exact Submodule.span ℚ {w | ∃ a b, (a, b) ∈ E ∧
    (delta a, (delta b : B → ℚ)) = w}

/-- Negating the right coordinates changes positive edge vectors into signed
edge differences. -/
def signedCoordinates : ((A → ℚ) × (B → ℚ)) ≃ₗ[ℚ] (A ⊕ B → ℚ) where
  toFun := fun w => Sum.elim w.1 (-w.2)
  invFun := fun w => (fun a => w (.inl a), fun b => -w (.inr b))
  left_inv := by intro w; ext x <;> simp
  right_inv := by intro w; funext x; cases x <;> simp
  map_add' := by intro w v; funext x; cases x <;> simp [add_comm]
  map_smul' := by intro c w; funext x; cases x <;> simp

omit [Fintype A] [Fintype B] in
theorem signedCoordinates_edge (a : A) (b : B) :
    signedCoordinates (delta a, (delta b : B → ℚ)) =
      (delta (.inl a) : A ⊕ B → ℚ) - delta (.inr b) := by
  classical
  funext x
  cases x <;> simp [signedCoordinates, delta]

omit [Fintype A] [Fintype B] in
theorem edgeDifferenceSpan_bipartite_eq_map (E : Set (A × B)) :
    edgeDifferenceSpan (bipartiteGraph E) =
      (bipartiteEdgeSpan E).map signedCoordinates.toLinearMap := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hxy, rfl⟩
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact False.elim hxy
      | inr b =>
        exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨a, b, hxy, rfl⟩,
          signedCoordinates_edge a b⟩
    | inr b =>
      cases y with
      | inr b' => exact False.elim hxy
      | inl a =>
        refine Submodule.mem_map.mpr ⟨-(delta a,
          (delta b : B → ℚ)),
          Submodule.neg_mem _ (Submodule.subset_span ⟨a, b, hxy, rfl⟩), ?_⟩
        rw [map_neg]
        change -signedCoordinates (delta a, delta b) = delta (.inr b) - delta (.inl a)
        rw [signedCoordinates_edge]
        abel
  · rw [bipartiteEdgeSpan, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨a, b, hab, rfl⟩, rfl⟩
    change signedCoordinates (delta a, (delta b : B → ℚ)) ∈ _
    rw [signedCoordinates_edge]
    exact Submodule.subset_span ⟨.inl a, .inr b, hab, rfl⟩

/-- Left and right totals on a bipartite connected component. Isolated
components are included, so their balance equation says that their sole
coordinate is zero. -/
noncomputable def leftComponentSum (E : Set (A × B))
    (C : (bipartiteGraph E).ConnectedComponent) (u : A → ℚ) : ℚ := by
  classical
  exact ∑ a : A, if (bipartiteGraph E).connectedComponentMk (.inl a) = C then u a else 0

noncomputable def rightComponentSum (E : Set (A × B))
    (C : (bipartiteGraph E).ConnectedComponent) (v : B → ℚ) : ℚ := by
  classical
  exact ∑ b : B, if (bipartiteGraph E).connectedComponentMk (.inr b) = C then v b else 0

theorem componentSumMap_signedCoordinates (E : Set (A × B))
    (C : (bipartiteGraph E).ConnectedComponent) (w : (A → ℚ) × (B → ℚ)) :
    componentSumMap (bipartiteGraph E) C (signedCoordinates w) =
      leftComponentSum E C w.1 - rightComponentSum E C w.2 := by
  classical
  rw [componentSumMap_eq_sum_ite, Fintype.sum_sum_type]
  change (∑ a : A, if (bipartiteGraph E).connectedComponentMk (.inl a) = C then w.1 a else 0) +
    (∑ b : B, if (bipartiteGraph E).connectedComponentMk (.inr b) = C then -w.2 b else 0) = _
  simp only [leftComponentSum, rightComponentSum, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> simp

/-- Lemma 4.1 in a uniform form: balance holds on every component, including
isolated components. Thus isolated-coordinate equations are included exactly.
-/
theorem mem_bipartiteEdgeSpan_iff_component_balance
    (E : Set (A × B)) (w : (A → ℚ) × (B → ℚ)) :
    w ∈ bipartiteEdgeSpan E ↔ ∀ C : (bipartiteGraph E).ConnectedComponent,
      leftComponentSum E C w.1 = rightComponentSum E C w.2 := by
  classical
  have hmap : w ∈ bipartiteEdgeSpan E ↔
      signedCoordinates w ∈ (bipartiteEdgeSpan E).map signedCoordinates.toLinearMap := by
    constructor
    · intro hw
      exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    · rintro ⟨v, hv, heq⟩
      have : v = w := signedCoordinates.injective heq
      simpa only [this] using hv
  rw [hmap, ← edgeDifferenceSpan_bipartite_eq_map, mem_edgeDifferenceSpan_iff]
  simp only [componentSumMap_signedCoordinates, sub_eq_zero]

/-- A bipartite connected component contains an edge. -/
def ComponentHasEdge (E : Set (A × B)) (C : (bipartiteGraph E).ConnectedComponent) : Prop :=
  ∃ a b, (a, b) ∈ E ∧ (bipartiteGraph E).connectedComponentMk (.inl a) = C

/-- Lemma 4.1 in the paper's split formulation: isolated coordinates vanish,
and every connected component containing an edge has equal left/right totals.
-/
theorem mem_bipartiteEdgeSpan_iff
    (E : Set (A × B)) (w : (A → ℚ) × (B → ℚ)) :
    w ∈ bipartiteEdgeSpan E ↔
      (∀ a : A, (∀ b : B, (a, b) ∉ E) → w.1 a = 0) ∧
      (∀ b : B, (∀ a : A, (a, b) ∉ E) → w.2 b = 0) ∧
      ∀ C : (bipartiteGraph E).ConnectedComponent, ComponentHasEdge E C →
        leftComponentSum E C w.1 = rightComponentSum E C w.2 := by
  classical
  constructor
  · intro hw
    have hbalance := (mem_bipartiteEdgeSpan_iff_component_balance E w).mp hw
    have hzero (C : (bipartiteGraph E).ConnectedComponent) :
        componentSumMap (bipartiteGraph E) C (signedCoordinates w) = 0 := by
      rw [componentSumMap_signedCoordinates, hbalance C, sub_self]
    refine ⟨?_, ?_, fun C _ => hbalance C⟩
    · intro a ha
      have hiso : ∀ y : A ⊕ B, ¬ (bipartiteGraph E).Adj (.inl a) y := by
        intro y
        cases y with
        | inl a' => exact not_false
        | inr b => exact ha b
      have hh := hzero ((bipartiteGraph E).connectedComponentMk (.inl a))
      rw [componentSumMap_isolated _ _ hiso] at hh
      exact hh
    · intro b hb
      have hiso : ∀ y : A ⊕ B, ¬ (bipartiteGraph E).Adj (.inr b) y := by
        intro y
        cases y with
        | inl a => exact hb a
        | inr b' => exact not_false
      have hh := hzero ((bipartiteGraph E).connectedComponentMk (.inr b))
      rw [componentSumMap_isolated _ _ hiso] at hh
      exact neg_eq_zero.mp hh
  · rintro ⟨hleft, hright, hbalance⟩
    have hnoedgezero (C : (bipartiteGraph E).ConnectedComponent) :
        ¬ ComponentHasEdge E C →
          componentSumMap (bipartiteGraph E) C (signedCoordinates w) = 0 := by
      refine C.ind (fun x => ?_)
      intro hno
      cases x with
      | inl a =>
        have ha : ∀ b : B, (a, b) ∉ E := by
          intro b hab
          exact hno ⟨a, b, hab, rfl⟩
        have hiso : ∀ y : A ⊕ B, ¬ (bipartiteGraph E).Adj (.inl a) y := by
          intro y
          cases y with
          | inl a' => exact not_false
          | inr b => exact ha b
        rw [componentSumMap_isolated _ _ hiso]
        exact hleft a ha
      | inr b =>
        have hb : ∀ a : A, (a, b) ∉ E := by
          intro a hab
          exact hno ⟨a, b, hab, SimpleGraph.ConnectedComponent.sound
            ((show (bipartiteGraph E).Adj (.inl a) (.inr b) from hab).reachable)⟩
        have hiso : ∀ y : A ⊕ B, ¬ (bipartiteGraph E).Adj (.inr b) y := by
          intro y
          cases y with
          | inl a => exact hb a
          | inr b' => exact not_false
        rw [componentSumMap_isolated _ _ hiso]
        change -w.2 b = 0
        rw [hright b hb, neg_zero]
    apply (mem_bipartiteEdgeSpan_iff_component_balance E w).mpr
    intro C
    by_cases he : ComponentHasEdge E C
    · exact hbalance C he
    · have hh := hnoedgezero C he
      rw [componentSumMap_signedCoordinates] at hh
      exact sub_eq_zero.mp hh

end Bipartite

end ImpDichotomy.Algorithm

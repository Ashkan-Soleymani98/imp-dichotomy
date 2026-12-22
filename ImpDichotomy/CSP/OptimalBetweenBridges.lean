import ImpDichotomy.CSP.AdjacentCongruences

/-!
# Optimal bridges between two different congruences

The same finite diagonal-maximality definition used for self-bridges is
extended to adjacent pairs of congruences.  Existence and reversal are
proved for actual bridge relations.  This is the general optimal bridge
notion used in Zhuk Lemma 8.18 and Theorem 8.22.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

structure IsOptimalBridgeBetween (c d : OperationCongruence w)
    (B : Set ((D × D) × (D × D))) : Prop where
  bridge : IsBridge c d B
  reflexive : BridgeReflexive B
  maximal : ∀ C : Set ((D × D) × (D × D)), IsBridge c d C → BridgeReflexive C →
    bridgeDiagonal B ⊆ bridgeDiagonal C → bridgeDiagonal C = bridgeDiagonal B

theorem exists_optimal_bridge_between [Finite D] {c d : OperationCongruence w}
    (hcd : AreAdjacent c d) : ∃ B : Set ((D × D) × (D × D)), IsOptimalBridgeBetween c d B := by
  classical
  obtain ⟨B₀, hB₀, href₀⟩ := hcd
  let candidates : Set (Set ((D × D) × (D × D))) := {B | IsBridge c d B ∧ BridgeReflexive B}
  obtain ⟨B, hB, hmax⟩ := Set.exists_max_image candidates (fun B => (bridgeDiagonal B).ncard)
    (Set.toFinite _) ⟨B₀, hB₀, href₀⟩
  refine ⟨B, hB.1, hB.2, ?_⟩
  intro C hC href hsub
  exact (Set.eq_of_subset_of_ncard_le hsub (hmax C ⟨hC, href⟩)).symm

theorem IsOptimalBridge.between {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) : IsOptimalBridgeBetween c c B :=
  ⟨hB.bridge, hB.reflexive, hB.maximal⟩

theorem IsOptimalBridgeBetween.flip {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsOptimalBridgeBetween c d B) :
    IsOptimalBridgeBetween d c (flipRelation B) := by
  refine ⟨hB.bridge.flip, hB.reflexive.flip, ?_⟩
  intro C hC href hsub
  have hrevsub : bridgeDiagonal B ⊆ bridgeDiagonal (flipRelation C) := by
    rintro ⟨a, b⟩ hab
    exact hsub (show (b, a) ∈ bridgeDiagonal (flipRelation B) from hab)
  have heq := hB.maximal (flipRelation C) hC.flip href.flip hrevsub
  ext p
  exact Eq.to_iff (congrArg (fun R => (p.2, p.1) ∈ R) heq)

theorem IsOptimalBridgeBetween.contains_left {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsOptimalBridgeBetween c d B) :
    congruencePairs c ⊆ bridgeDiagonal B := by
  rintro ⟨a, b⟩ hab
  exact hB.bridge.left_stable _ _ _ _ _ _ (c.setoid.symm hab) (c.setoid.symm hab) (hB.reflexive b)

theorem IsOptimalBridgeBetween.contains_right {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsOptimalBridgeBetween c d B) :
    congruencePairs d ⊆ bridgeDiagonal B := by
  rintro ⟨a, b⟩ hab
  exact hB.bridge.right_stable _ _ _ _ _ _ hab hab (hB.reflexive a)

end ImpDichotomy.CSP.Relations

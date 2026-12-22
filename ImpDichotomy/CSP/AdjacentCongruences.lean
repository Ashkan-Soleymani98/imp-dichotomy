import ImpDichotomy.CSP.OptimalBridges

/-!
# Adjacent irreducible congruences have the same optimal diagonal

This proves Zhuk Lemma 6.4 by composing actual bridges.  All optimality
arguments use the proved finite existence and diagonal-maximality notion;
no `Opt` choice or adjacency theorem is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {t : (Fin k → D) → D}

def AreAdjacent (c d : OperationCongruence t) : Prop :=
  ∃ B : Set ((D × D) × (D × D)), IsBridge c d B ∧ BridgeReflexive B

theorem adjacent_self {c : OperationCongruence t} (hc : congruencePairs c ≠ Set.univ) :
    AreAdjacent c c := ⟨selfBridge c, selfBridge_isBridge c hc, selfBridge_reflexive c⟩

theorem AreAdjacent.symm {c d : OperationCongruence t} (h : AreAdjacent c d) :
    AreAdjacent d c := by
  obtain ⟨B, hB, href⟩ := h
  exact ⟨flipRelation B, hB.flip, href.flip⟩

theorem AreAdjacent.trans [Finite D] {c d e : OperationCongruence t}
    (hcd : AreAdjacent c d) (hde : AreAdjacent d e) (hd : IsIrreducibleCongruence d) :
    AreAdjacent c e := by
  obtain ⟨B, hB, hrefB⟩ := hcd
  obtain ⟨C, hC, hrefC⟩ := hde
  exact ⟨relationCompose B C, hB.compose hC hd, hrefB.compose hrefC⟩

theorem IsOptimalBridge.diagonal_subset_of_reflexive_bridge [Finite D]
    {c d : OperationCongruence t}
    {B C X : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hC : IsOptimalBridge d C)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (hX : IsBridge c d X) (hrefX : BridgeReflexive X) :
    bridgeDiagonal C ⊆ bridgeDiagonal B := by
  let Y := relationCompose (relationCompose (relationCompose B X) C) (flipRelation X)
  have hY : IsBridge c c Y :=
    ((hB.bridge.compose hX hc).compose hC.bridge hd).compose hX.flip hd
  have hrefY : BridgeReflexive Y :=
    ((hB.reflexive.compose hrefX).compose hC.reflexive).compose hrefX.flip
  have hBsub : bridgeDiagonal B ⊆ bridgeDiagonal Y := by
    rintro ⟨a, b⟩ hab
    exact ⟨(b, b), ⟨(b, b), ⟨(b, b), hab, hrefX b⟩, hC.reflexive b⟩, hrefX b⟩
  have heq := hB.maximal Y hY hrefY hBsub
  rintro ⟨a, b⟩ hab
  have hmem : (a, b) ∈ bridgeDiagonal Y :=
    ⟨(b, b), ⟨(a, a), ⟨(a, a), hB.reflexive a, hrefX a⟩, hab⟩, hrefX b⟩
  exact (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mp hmem

/-- Lemma 6.4, stated for arbitrary actual optimal representatives. -/
theorem optimal_diagonal_eq_of_adjacent [Finite D]
    {c d : OperationCongruence t} {B C : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hC : IsOptimalBridge d C)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (hcd : AreAdjacent c d) : bridgeDiagonal B = bridgeDiagonal C := by
  obtain ⟨X, hX, hrefX⟩ := hcd
  exact Set.Subset.antisymm
    (hC.diagonal_subset_of_reflexive_bridge hB hd hc hX.flip hrefX.flip)
    (hB.diagonal_subset_of_reflexive_bridge hC hc hd hX hrefX)

end ImpDichotomy.CSP.Relations

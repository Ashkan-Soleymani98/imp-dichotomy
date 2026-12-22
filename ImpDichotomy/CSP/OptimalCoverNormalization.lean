import ImpDichotomy.CSP.OptimalBridges
import ImpDichotomy.CSP.TrimmedBridges
import ImpDichotomy.CSP.SplitCongruenceTables

/-!
# The explicit optimal-bridge normalization in Zhuk 9.13, Case 2

Use two original bridge rows with a common last pair, require the first
coordinates to be in its diagonal, and restrict the second row to the
actual least stable cover.  The constructed pp relation is an optimal
bridge with exactly the original diagonal and the two extra containments
needed by the later replacement argument.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def coverAlignedBridge (B : Set ((D × D) × (D × D))) (ω : Set (D × D)) :
    Set ((D × D) × (D × D)) :=
  {p | ∃ z : D × D, (p.1, z) ∈ B ∧ (p.2, z) ∈ B ∧
    (p.1.1, p.2.1) ∈ bridgeDiagonal B ∧ p.2 ∈ ω}

theorem coverAlignedBridge_diagonal {B : Set ((D × D) × (D × D))}
    (href : BridgeReflexive B) {ω : Set (D × D)} (hω : ∀ a : D, (a, a) ∈ ω) :
    bridgeDiagonal (coverAlignedBridge B ω) = bridgeDiagonal B := by
  ext p
  constructor
  · rintro ⟨z, _, _, hdiag, _⟩
    exact hdiag
  · intro hp
    exact ⟨(p.2, p.2), hp, href p.2, hp, hω p.2⟩

theorem coverAlignedBridge_reflexive {B : Set ((D × D) × (D × D))}
    (href : BridgeReflexive B) {ω : Set (D × D)} (hω : ∀ a : D, (a, a) ∈ ω) :
    BridgeReflexive (coverAlignedBridge B ω) :=
  fun a => ⟨(a, a), href a, href a, href a, hω a⟩

theorem coverAlignedBridge_diagonal_pair {B : Set ((D × D) × (D × D))}
    {ω : Set (D × D)} {a₁ a₂ b₁ b₂ : D}
    (h : ((a₁, a₂), (b₁, b₂)) ∈ coverAlignedBridge B ω) :
    (a₁, b₁) ∈ bridgeDiagonal B := h.choose_spec.2.2.1

theorem coverAlignedBridge_second_pair {B : Set ((D × D) × (D × D))}
    {ω : Set (D × D)} {a₁ a₂ b₁ b₂ : D}
    (h : ((a₁, a₂), (b₁, b₂)) ∈ coverAlignedBridge B ω) : (b₁, b₂) ∈ ω :=
  h.choose_spec.2.2.2

theorem coverAlignedBridge_isBridge [Finite D] {c : OperationCongruence w}
    (hc : IsIrreducibleCongruence c) {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (href : BridgeReflexive B) :
    IsBridge c c (coverAlignedBridge B (chosenStableCover hc)) := by
  have hin : chosenStableCover hc ⊆ Prod.fst '' B :=
    chosenStableCover_least hc hB.leftProjection_compatible hB.leftProjection_stable hB.left_projection
  have hpair : ∀ p ∈ chosenStableCover hc,
      (p, p) ∈ coverAlignedBridge B (chosenStableCover hc) := by
    intro p hp
    obtain ⟨⟨u, z⟩, hmem, hu⟩ := hin hp
    change u = p at hu
    subst u
    exact ⟨z, hmem, hmem, href p.1, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    choose z haz hbz hdiag hb using hab
    refine ⟨Algebra.productOperation w w z, hB.compatible a z haz, hB.compatible b z hbz,
      hB.diagonal_compatible (fun r => (a r).1) (fun r => (b r).1) hdiag,
      chosenStableCover_compatible hc (fun r => (b r).1) (fun r => (b r).2) hb⟩
  · rintro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ ⟨z, ha, hb, hdiag, hω⟩
    exact ⟨z, hB.left_stable _ _ _ _ _ _ ha₁ ha₂ ha, hb,
      hB.left_stable a₁ a₁ a₁' a₁' b₁ b₁ ha₁ ha₁ hdiag, hω⟩
  · rintro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ ⟨z, ha, hb, hdiag, hω⟩
    exact ⟨z, ha, hB.left_stable _ _ _ _ _ _ hb₁ hb₂ hb,
      hB.right_stable a₁ a₁ b₁ b₁ b₁' b₁' hb₁ hb₁ hdiag,
      (chosenStableCover_stable hc).2 b₁' b₂ b₂' hb₂
        ((chosenStableCover_stable hc).1 b₁ b₂ b₁' hb₁ hω)⟩
  · apply (chosenStableCover_strict hc).trans_le
    intro p hp
    exact ⟨(p, p), hpair p hp, rfl⟩
  · apply (chosenStableCover_strict hc).trans_le
    intro p hp
    exact ⟨(p, p), hpair p hp, rfl⟩
  · rintro a₁ a₂ b₁ b₂ ⟨⟨z₁, z₂⟩, ha, hb, _, _⟩
    exact (hB.matching a₁ a₂ z₁ z₂ ha).trans (hB.matching b₁ b₂ z₁ z₂ hb).symm

theorem IsOptimalBridge.coverAligned_optimal [Finite D] {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c) :
    IsOptimalBridge c (coverAlignedBridge B (chosenStableCover hc)) := by
  have hdiag := coverAlignedBridge_diagonal hB.reflexive (chosenStableCover_reflexive hc)
  refine ⟨coverAlignedBridge_isBridge hc hB.bridge hB.reflexive,
    coverAlignedBridge_reflexive hB.reflexive (chosenStableCover_reflexive hc), ?_⟩
  intro C hC hrefC hsub
  have hsub' : bridgeDiagonal B ⊆ bridgeDiagonal C := hdiag ▸ hsub
  exact (hB.maximal C hC hrefC hsub').trans hdiag.symm

end ImpDichotomy.CSP.Relations

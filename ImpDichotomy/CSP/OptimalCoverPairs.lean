import ImpDichotomy.CSP.OptimalCoverNormalization

/-! # Every actual stable-cover pair has a diagonal normalized bridge row -/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} [Finite D]

theorem coverAlignedBridge_pair_of_cover {c : OperationCongruence w}
    (hc : IsIrreducibleCongruence c) {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (href : BridgeReflexive B)
    {p : D × D} (hp : p ∈ chosenStableCover hc) :
    (p, p) ∈ coverAlignedBridge B (chosenStableCover hc) := by
  have hin : chosenStableCover hc ⊆ Prod.fst '' B :=
    chosenStableCover_least hc hB.leftProjection_compatible hB.leftProjection_stable hB.left_projection
  obtain ⟨⟨q, z⟩, hmem, hq⟩ := hin hp
  change q = p at hq
  subst q
  exact ⟨z, hmem, hmem, href p.1, hp⟩

end ImpDichotomy.CSP.Relations

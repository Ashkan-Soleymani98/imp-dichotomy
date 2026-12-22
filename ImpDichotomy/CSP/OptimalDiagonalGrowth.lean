import ImpDichotomy.CSP.ProfiledHeterogeneousBridges

/-!
# Strict self-optimal diagonals from actual enlarged bridge forks

Any reflexive self-bridge is dominated by every optimal self-bridge.  In
particular, strict endpoint-fork growth of an actual reflexive bridge
forces the optimal diagonal to strictly contain the original congruence.
These finite composition arguments are the self-optimal step of source
8.22, rather than an assumed optimal-diagonal propagation principle.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}
    {c : OperationCongruence w}

/-- The optimal diagonal contains the diagonal of every actual reflexive
self-bridge, not only those which themselves are optimal. -/
theorem IsOptimalBridge.contains_reflexive_diagonal [Finite D]
    {B C : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c)
    (hC : IsBridge c c C) (href : BridgeReflexive C) :
    bridgeDiagonal C ⊆ bridgeDiagonal B := by
  have hcomp := hB.bridge.compose hC hc
  have hrefcomp := hB.reflexive.compose href
  have hBsub : bridgeDiagonal B ⊆ bridgeDiagonal (relationCompose B C) := by
    rintro ⟨a, b⟩ hab
    exact ⟨(b, b), hab, href b⟩
  have heq := hB.maximal _ hcomp hrefcomp hBsub
  rintro ⟨a, b⟩ hab
  have hm : (a, b) ∈ bridgeDiagonal (relationCompose B C) :=
    ⟨(a, a), hB.reflexive a, hab⟩
  exact (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mp hm

/-- An actual linked pair outside the congruence already forces strict
optimal growth whenever the reflexive self-bridge contains that pair. -/
theorem IsOptimalBridge.diagonal_strict_of_reflexive_witness [Finite D]
    {B C : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c)
    (hC : IsBridge c c C) (href : BridgeReflexive C)
    {a b : D} (hab : (a, b) ∈ bridgeDiagonal C) (hout : ¬c.setoid.r a b) :
    congruencePairs c ⊂ bridgeDiagonal B := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨hB.contains_congruence, ?_⟩
  intro heq
  have hm := hB.contains_reflexive_diagonal hc hC href hab
  exact hout ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mpr hm)

/-- If a reflexive self-bridge has enlarged forks, an optimal diagonal
cannot equal the original congruence. -/
theorem IsOptimalBridge.diagonal_strict_of_expanded_reflexive [Finite D]
    {B C : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c)
    (hC : IsBridge c c C) (href : BridgeReflexive C)
    (hexp : BridgeForkExpanded c c C) :
    congruencePairs c ⊂ bridgeDiagonal B := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨hB.contains_congruence, ?_⟩
  intro heq
  have hsub : bridgeDiagonal C ⊆ congruencePairs c := by
    intro p hp
    exact (Eq.to_iff (congrArg (fun R => p ∈ R) heq)).mpr
      (hB.contains_reflexive_diagonal hc hC href hp)
  obtain ⟨p, ⟨b, hab, ha'b⟩, hpnot⟩ := Set.exists_of_ssubset hexp.1
  have habc : c.setoid.r p.1 b := @hsub (p.1, b) hab
  have ha'bc : c.setoid.r p.2 b := @hsub (p.2, b) ha'b
  exact hpnot (c.setoid.trans habc (c.setoid.symm ha'bc))

/-- Strictness of an optimal diagonal gives the exact enlarged-fork
certificate needed by the proved composition rules. -/
theorem IsOptimalBridge.fork_expanded_of_strict [Finite D]
    {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c)
    (hstrict : congruencePairs c ⊂ bridgeDiagonal B) :
    BridgeForkExpanded c c B := by
  have hleft := binaryLeftFork_congruence (hB.diagonalCongruence hc)
  have hright := binaryRightFork_congruence (hB.diagonalCongruence hc)
  exact ⟨hleft.symm ▸ hstrict, hright.symm ▸ hstrict⟩

end ImpDichotomy.CSP.Relations

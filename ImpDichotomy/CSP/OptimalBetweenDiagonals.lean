import ImpDichotomy.CSP.DistinctOptimalBridges
import ImpDichotomy.CSP.ProjectedForkGrowth

/-!
# Congruence diagonals and the local optimal-bridge fork dichotomy

An optimal bridge between two irreducible congruences has an actual
congruence as its diagonal.  The proved strict-diagonal theorem then gives
the two-sided fork alternative used in Zhuk Theorem 8.22: exact endpoint
congruences, or strict growth at both ends.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ}

def BridgeForkExact {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (c : OperationCongruence tD) (d : OperationCongruence tE)
    (B : Set ((D × D) × (E × E))) : Prop :=
  binaryLeftFork (bridgeDiagonal B) = congruencePairs c ∧
    binaryRightFork (bridgeDiagonal B) = congruencePairs d

def BridgeForkExpanded {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (c : OperationCongruence tD) (d : OperationCongruence tE)
    (B : Set ((D × D) × (E × E))) : Prop :=
  congruencePairs c ⊂ binaryLeftFork (bridgeDiagonal B) ∧
    congruencePairs d ⊂ binaryRightFork (bridgeDiagonal B)

variable {w : (Fin k → D) → D}

theorem IsOptimalBridgeBetween.diagonal_eq_triple [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) :
    bridgeDiagonal (relationCompose (relationCompose B (flipRelation B)) B) = bridgeDiagonal B := by
  have hbridge := (hB.bridge.compose hB.bridge.flip hd).compose hB.bridge hc
  have href := (hB.reflexive.compose hB.reflexive.flip).compose hB.reflexive
  apply hB.maximal _ hbridge href
  rintro ⟨a, b⟩ hab
  exact ⟨(b, b), ⟨(b, b), hab, hB.reflexive b⟩, hB.reflexive b⟩

theorem IsOptimalBridgeBetween.diagonal_symm [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    {a b : D} (hab : (a, b) ∈ bridgeDiagonal B) : (b, a) ∈ bridgeDiagonal B := by
  have hm : (b, a) ∈ bridgeDiagonal (relationCompose (relationCompose B (flipRelation B)) B) :=
    ⟨(a, a), ⟨(b, b), hB.reflexive b, hab⟩, hB.reflexive a⟩
  exact (Eq.to_iff (congrArg (fun R => (b, a) ∈ R) (hB.diagonal_eq_triple hc hd))).mp hm

theorem IsOptimalBridgeBetween.diagonal_trans [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    {a b z : D} (hab : (a, b) ∈ bridgeDiagonal B) (hbz : (b, z) ∈ bridgeDiagonal B) :
    (a, z) ∈ bridgeDiagonal B := by
  have hm : (a, z) ∈ bridgeDiagonal (relationCompose (relationCompose B (flipRelation B)) B) :=
    ⟨(b, b), ⟨(b, b), hab, hB.reflexive b⟩, hbz⟩
  exact (Eq.to_iff (congrArg (fun R => (a, z) ∈ R) (hB.diagonal_eq_triple hc hd))).mp hm

def IsOptimalBridgeBetween.diagonalCongruence [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) : OperationCongruence w where
  setoid := ⟨fun a b => (a, b) ∈ bridgeDiagonal B,
    ⟨hB.reflexive.diagonal, fun h => hB.diagonal_symm hc hd h,
      fun h h' => hB.diagonal_trans hc hd h h'⟩⟩
  compatible := hB.bridge.diagonal_compatible

theorem binaryLeftFork_congruence (c : OperationCongruence w) :
    binaryLeftFork (congruencePairs c) = congruencePairs c := by
  ext p
  constructor
  · rintro ⟨b, hab, ha'b⟩
    exact c.setoid.trans hab (c.setoid.symm ha'b)
  · intro hp
    exact ⟨p.2, hp, c.setoid.refl _⟩

theorem binaryRightFork_congruence (c : OperationCongruence w) :
    binaryRightFork (congruencePairs c) = congruencePairs c := by
  ext p
  constructor
  · rintro ⟨a, hab, hab'⟩
    exact c.setoid.trans (c.setoid.symm hab) hab'
  · intro hp
    exact ⟨p.1, c.setoid.refl _, hp⟩

theorem IsOptimalBridgeBetween.diagonal_forks [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) :
    binaryLeftFork (bridgeDiagonal B) = bridgeDiagonal B ∧
      binaryRightFork (bridgeDiagonal B) = bridgeDiagonal B :=
  ⟨binaryLeftFork_congruence (hB.diagonalCongruence hc hd),
    binaryRightFork_congruence (hB.diagonalCongruence hc hd)⟩

/-- The actual optimal-between bridge has exactly the two endpoint-fork
behaviors used in source 8.22; no fork alternative is assumed. -/
theorem IsOptimalBridgeBetween.fork_dichotomy [Finite D]
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) :
    BridgeForkExact c d B ∨ BridgeForkExpanded c d B := by
  obtain ⟨hleft, hright⟩ := hB.diagonal_forks hc hd
  by_cases hcd : c = d
  · subst d
    by_cases heq : bridgeDiagonal B = congruencePairs c
    · exact Or.inl ⟨hleft.trans heq, hright.trans heq⟩
    · have hstrict : congruencePairs c ⊂ bridgeDiagonal B :=
        Set.ssubset_iff_subset_ne.mpr ⟨hB.contains_left, fun h => heq h.symm⟩
      exact Or.inr ⟨hleft.symm ▸ hstrict, hright.symm ▸ hstrict⟩
  · exact Or.inr ⟨hleft.symm ▸ hB.diagonal_strict_left hw hk hc hd hcd,
      hright.symm ▸ hB.diagonal_strict_right hw hk hc hd hcd⟩

end ImpDichotomy.CSP.Relations

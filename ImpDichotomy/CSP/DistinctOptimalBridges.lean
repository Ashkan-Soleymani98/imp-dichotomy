import ImpDichotomy.CSP.OptimalBetweenBridges
import ImpDichotomy.CSP.NormalizedEpsilonBridges
import ImpDichotomy.CSP.BridgeCoverRestrictions
import ImpDichotomy.Algebra.MaximalCongruences

/-!
# Distinct irreducible congruences have strictly larger optimal diagonals

Zhuk Lemma 8.18.  Starting only with the original optimal reflexive
bridge, the proof constructs its cross-aligned and least-projection
normalizations, minimum polynomial retract, special term, exact forks,
and actual epsilon relation.  Composing epsilon produces an actual
competing bridge with a strictly larger diagonal, contradicting
optimality.  No intermediate normalization, retract, pointed identity,
fork equality, or epsilon correctness is assumed.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

/-- Source 8.18, for an arbitrary actual WNU of arity at least two. -/
theorem IsOptimalBridgeBetween.diagonal_strict_right [Finite D]
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) (hne : c ≠ d) :
    congruencePairs d ⊂ bridgeDiagonal B := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hB.contains_right, ?_⟩
  intro hEq
  have hdiagB : bridgeDiagonal B = congruencePairs d := hEq.symm
  have hcd : congruencePairs c ⊆ congruencePairs d := by
    intro p hp
    exact (Eq.to_iff (congrArg (fun R => p ∈ R) hdiagB)).mp (hB.contains_left hp)
  have hcdRel (a b : D) (hab : c.setoid.r a b) : d.setoid.r a b :=
    hcd (show (a, b) ∈ congruencePairs c from hab)
  have hstrictcd : congruencePairs c ⊂ congruencePairs d := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨hcd, ?_⟩
    intro heq
    apply hne
    apply OperationCongruence.ext
    intro a b
    exact Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)
  have hdstable : StableBinary (congruencePairs c) (congruencePairs d) := by
    constructor
    · intro a b a' haa' hab
      exact d.setoid.trans (d.setoid.symm (hcdRel _ _ haa')) hab
    · intro a b b' hbb' hab
      exact d.setoid.trans hab (hcdRel _ _ hbb')
  obtain ⟨C, hC, hrefC, hdiagC, hcrossC⟩ := hB.bridge.exists_cross_aligned hB.reflexive hdiagB
  obtain ⟨N, hN, hrefN, hNC, hdiagNC, hleastc, hleastd⟩ :=
    hC.exists_least_projection_restriction hc hd hrefC
  have hdiagN : bridgeDiagonal N = congruencePairs d := hdiagNC.trans hdiagC
  have hcrossN : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ N → d.setoid.r a₁ b₂ :=
    fun _ _ _ _ hp => hcrossC _ _ _ _ (hNC hp)
  have hleftN : Prod.fst '' N ⊆ congruencePairs d :=
    hleastc _ d.compatible hdstable hstrictcd
  obtain ⟨hE, hrefE, a, b, hnot, hdiagE⟩ :=
    normalized_epsilon_isBridge hw hk hN hrefN hdiagN hcrossN hleftN hleastd
  let T := relationCompose N (epsilonRelation N)
  have hT : IsBridge c d T := hN.compose hE hd
  have hrefT : BridgeReflexive T := hrefN.compose hrefE
  have hsub : bridgeDiagonal B ⊆ bridgeDiagonal T := by
    rintro ⟨x, y⟩ hxy
    have hdxy : (x, y) ∈ congruencePairs d :=
      (Eq.to_iff (congrArg (fun R => (x, y) ∈ R) hdiagB)).mp hxy
    have hnxy : (x, y) ∈ bridgeDiagonal N :=
      (Eq.to_iff (congrArg (fun R => (x, y) ∈ R) hdiagN)).mpr hdxy
    exact ⟨(y, y), hnxy, hrefE y⟩
  have houtside : (a, b) ∈ bridgeDiagonal T := ⟨(a, a), hrefN a, hdiagE⟩
  have hTeq := hB.maximal T hT hrefT hsub
  have hinB : (a, b) ∈ bridgeDiagonal B :=
    (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hTeq)).mp houtside
  exact hnot ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hdiagB)).mp hinB)

/-- The symmetric strictness also follows, using the actual reversed
optimal bridge and symmetry of the original congruence relation. -/
theorem IsOptimalBridgeBetween.diagonal_strict_left [Finite D]
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridgeBetween c d B)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d) (hne : c ≠ d) :
    congruencePairs c ⊂ bridgeDiagonal B := by
  have hflip := hB.flip.diagonal_strict_right hw hk hd hc hne.symm
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hB.contains_left, ?_⟩
  intro heq
  have hflipEq : congruencePairs c = bridgeDiagonal (flipRelation B) := by
    ext p
    constructor
    · intro hp
      exact (Eq.to_iff (congrArg (fun R => (p.2, p.1) ∈ R) heq)).mp (c.setoid.symm hp)
    · intro hp
      have hc' : c.setoid.r p.2 p.1 :=
        (Eq.to_iff (congrArg (fun R => (p.2, p.1) ∈ R) heq)).mpr hp
      exact c.setoid.symm hc'
  exact hflip.ne hflipEq

end ImpDichotomy.CSP.Relations

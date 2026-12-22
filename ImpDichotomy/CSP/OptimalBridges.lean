import ImpDichotomy.CSP.ReflexiveBridges

/-!
# Optimal reflexive bridge diagonals

An optimal bridge exists by maximizing the finite diagonal relation.  Its
diagonal is an actual operation congruence, and the diagonal is independent
of the chosen optimal bridge.  The proof uses the proved bridge composition
theorem to construct the `R ; R^-1 ; R` competitor from Zhuk Section 6.6.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {t : (Fin k → D) → D}

structure IsOptimalBridge (c : OperationCongruence t)
    (B : Set ((D × D) × (D × D))) : Prop where
  bridge : IsBridge c c B
  reflexive : BridgeReflexive B
  maximal : ∀ C : Set ((D × D) × (D × D)), IsBridge c c C → BridgeReflexive C →
    bridgeDiagonal B ⊆ bridgeDiagonal C → bridgeDiagonal C = bridgeDiagonal B

theorem exists_optimal_bridge [Finite D] (c : OperationCongruence t)
    (hc : congruencePairs c ≠ Set.univ) :
    ∃ B : Set ((D × D) × (D × D)), IsOptimalBridge c B := by
  classical
  let candidates : Set (Set ((D × D) × (D × D))) :=
    {B | IsBridge c c B ∧ BridgeReflexive B}
  obtain ⟨B, hB, hmax⟩ := Set.exists_max_image candidates (fun B => (bridgeDiagonal B).ncard)
    (Set.toFinite _) ⟨selfBridge c, selfBridge_isBridge c hc, selfBridge_reflexive c⟩
  refine ⟨B, hB.1, hB.2, ?_⟩
  intro C hC href hsub
  exact (Set.eq_of_subset_of_ncard_le hsub (hmax C ⟨hC, href⟩)).symm

theorem IsOptimalBridge.diagonal_eq_triple [Finite D]
    {c : OperationCongruence t} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c) :
    bridgeDiagonal (relationCompose (relationCompose B (flipRelation B)) B) = bridgeDiagonal B := by
  have hbridge := (hB.bridge.compose hB.bridge.flip hc).compose hB.bridge hc
  have href := (hB.reflexive.compose hB.reflexive.flip).compose hB.reflexive
  apply hB.maximal _ hbridge href
  rintro ⟨a, b⟩ hab
  exact ⟨(b, b), ⟨(b, b), hab, hB.reflexive b⟩, hB.reflexive b⟩

theorem IsOptimalBridge.diagonal_symm [Finite D]
    {c : OperationCongruence t} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c)
    {a b : D} (hab : (a, b) ∈ bridgeDiagonal B) : (b, a) ∈ bridgeDiagonal B := by
  have hmem : (b, a) ∈ bridgeDiagonal (relationCompose (relationCompose B (flipRelation B)) B) :=
    ⟨(a, a), ⟨(b, b), hB.reflexive b, hab⟩, hB.reflexive a⟩
  exact (Eq.to_iff (congrArg (fun R => (b, a) ∈ R) (hB.diagonal_eq_triple hc))).mp hmem

theorem IsOptimalBridge.diagonal_trans [Finite D]
    {c : OperationCongruence t} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c)
    {a b z : D} (hab : (a, b) ∈ bridgeDiagonal B) (hbz : (b, z) ∈ bridgeDiagonal B) :
    (a, z) ∈ bridgeDiagonal B := by
  have hmem : (a, z) ∈ bridgeDiagonal (relationCompose (relationCompose B (flipRelation B)) B) :=
    ⟨(b, b), ⟨(b, b), hab, hB.reflexive b⟩, hbz⟩
  exact (Eq.to_iff (congrArg (fun R => (a, z) ∈ R) (hB.diagonal_eq_triple hc))).mp hmem

/-- The optimal diagonal is an actual compatible equivalence relation. -/
def IsOptimalBridge.diagonalCongruence [Finite D]
    {c : OperationCongruence t} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hc : IsIrreducibleCongruence c) : OperationCongruence t where
  setoid := ⟨fun a b => (a, b) ∈ bridgeDiagonal B,
    ⟨hB.reflexive.diagonal, fun h => hB.diagonal_symm hc h,
      fun h h' => hB.diagonal_trans hc h h'⟩⟩
  compatible := hB.bridge.diagonal_compatible

theorem IsOptimalBridge.contains_congruence
    {c : OperationCongruence t} {B : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) : congruencePairs c ⊆ bridgeDiagonal B := by
  rintro ⟨a, b⟩ hab
  exact hB.bridge.right_stable a a a a b b hab hab (hB.reflexive a)

/-- The congruence denoted by `Opt(c)` is independent of the maximal
reflexive bridge selected. -/
theorem IsOptimalBridge.diagonal_unique [Finite D]
    {c : OperationCongruence t} {B C : Set ((D × D) × (D × D))}
    (hB : IsOptimalBridge c B) (hC : IsOptimalBridge c C) (hc : IsIrreducibleCongruence c) :
    bridgeDiagonal B = bridgeDiagonal C := by
  have hbridge := hB.bridge.compose hC.bridge hc
  have href := hB.reflexive.compose hC.reflexive
  have hBsub : bridgeDiagonal B ⊆ bridgeDiagonal (relationCompose B C) := by
    rintro ⟨a, b⟩ hab
    exact ⟨(b, b), hab, hC.reflexive b⟩
  have hCsub : bridgeDiagonal C ⊆ bridgeDiagonal (relationCompose B C) := by
    rintro ⟨a, b⟩ hab
    exact ⟨(a, a), hB.reflexive a, hab⟩
  exact (hB.maximal _ hbridge href hBsub).symm.trans (hC.maximal _ hbridge href hCsub)

end ImpDichotomy.CSP.Relations

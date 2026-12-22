import ImpDichotomy.CSP.FullBridgePrimeCertificate

/-!
# Trimming an actual bridge to the least stable extension

The normalized bridge is intersected with a chosen compatible stable pair
relation in both pair coordinates.  Pair reflexivity proves both resulting
projections exactly, so the constructed relation is a genuine bridge with
a full diagonal.  This supplies the input to Corollary 8.17.1.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def trimmedBridge (B : Set ((D × D) × (D × D))) (ω : Set (D × D)) :
    Set ((D × D) × (D × D)) := {p | p ∈ B ∧ p.1 ∈ ω ∧ p.2 ∈ ω}

theorem trimmedBridge_leftProjection {B : Set ((D × D) × (D × D))}
    (hpair : PairReflexive B) {ω : Set (D × D)} (hin : ω ⊆ Prod.fst '' B) :
    Prod.fst '' trimmedBridge B ω = ω := by
  ext p
  rw [mem_leftProjection_iff]
  constructor
  · rintro ⟨q, _, hp, _⟩
    exact hp
  · intro hp
    exact ⟨p, hpair _ (hin hp), hp, hp⟩

theorem trimmedBridge_rightProjection {B : Set ((D × D) × (D × D))}
    (hpair : PairReflexive B) {ω : Set (D × D)} (hin : ω ⊆ Prod.fst '' B) :
    Prod.snd '' trimmedBridge B ω = ω := by
  ext p
  rw [mem_rightProjection_iff]
  constructor
  · rintro ⟨q, _, _, hp⟩
    exact hp
  · intro hp
    exact ⟨p, hpair _ (hin hp), hp, hp⟩

theorem trimmedBridge_isBridge {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B) (hpair : PairReflexive B)
    {ω : Set (D × D)} (hω : IsMinimalStableExtension c ω) (hin : ω ⊆ Prod.fst '' B) :
    IsBridge c c (trimmedBridge B ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact ⟨hB.compatible a b (fun r => (hab r).1),
      hω.compatible (fun r => (a r).1) (fun r => (a r).2) (fun r => (hab r).2.1),
      hω.compatible (fun r => (b r).1) (fun r => (b r).2) (fun r => (hab r).2.2)⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab
    exact ⟨hB.left_stable a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab.1,
      hω.stable.2 a₁' a₂ a₂' ha₂ (hω.stable.1 a₁ a₂ a₁' ha₁ hab.2.1), hab.2.2⟩
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab
    exact ⟨hB.right_stable a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab.1, hab.2.1,
      hω.stable.2 b₁' b₂ b₂' hb₂ (hω.stable.1 b₁ b₂ b₁' hb₁ hab.2.2)⟩
  · rw [trimmedBridge_leftProjection hpair hin]
    exact hω.strict
  · rw [trimmedBridge_rightProjection hpair hin]
    exact hω.strict
  · intro a₁ a₂ b₁ b₂ hab
    exact hB.matching a₁ a₂ b₁ b₂ hab.1

theorem trimmedBridge_diagonal_full {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hfull : bridgeDiagonal B = Set.univ)
    {ω : Set (D × D)} (hω : congruencePairs c ⊆ ω) :
    bridgeDiagonal (trimmedBridge B ω) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  exact ⟨(Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hfull)).mpr (Set.mem_univ _),
    hω (c.setoid.refl a), hω (c.setoid.refl b)⟩

/-- Corollary 8.17.1: an actual least stable extension and its prime
certificate are constructed from irreducibility and a full-diagonal
bridge.  The least-extension premise is fully discharged. -/
theorem IsIrreducibleCongruence.exists_primePairCertificate [Finite D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k) {c : OperationCongruence w}
    (hc : IsIrreducibleCongruence c) {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) :
    ∃ ω : Set (D × D), CompatibleRelation w w ω ∧ StableBinary (congruencePairs c) ω ∧
      congruencePairs c ⊂ ω ∧
      (∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs c) δ →
        congruencePairs c ⊂ δ → ω ⊆ δ) ∧ Nonempty (PrimePairCertificate c ω) := by
  obtain ⟨ω, hω, hstable, hstrict, hleast⟩ := hc.exists_cover
  have hminimal : IsMinimalStableExtension c ω := by
    refine ⟨hω, hstable, hstrict, ?_⟩
    intro δ hδ hδstable hδstrict hδω
    exact Set.Subset.antisymm hδω (hleast δ hδ hδstable hδstrict)
  let N := bridgeSymmetrization B
  have hN : IsBridge c c N := hB.symmetrization
  have hNfull : bridgeDiagonal N = Set.univ := bridgeSymmetrization_diagonal_full hfull
  have hNpair : PairReflexive N := bridgeSymmetrization_pairReflexive B
  have hin : ω ⊆ Prod.fst '' N :=
    hleast _ hN.leftProjection_compatible hN.leftProjection_stable hN.left_projection
  have htrim := trimmedBridge_isBridge hN hNpair hminimal hin
  have htrimfull := trimmedBridge_diagonal_full (c := c) hNfull hstrict.le
  have htrimminimal : IsMinimalStableExtension c (Prod.fst '' trimmedBridge N ω) := by
    rw [trimmedBridge_leftProjection hNpair hin]
    exact hminimal
  obtain ⟨C⟩ := primePairCertificate_of_full_bridge hw hk htrim htrimfull htrimminimal
  rw [trimmedBridge_leftProjection hNpair hin] at C
  exact ⟨ω, hω, hstable, hstrict, hleast, ⟨C⟩⟩

end ImpDichotomy.CSP.Relations

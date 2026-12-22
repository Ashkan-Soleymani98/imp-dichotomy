import ImpDichotomy.CSP.CrossAlignedBridges

/-!
# Restricting bridge projections to the actual least stable extensions

This is the second normalization in Zhuk Lemma 8.18.  Irreducibility
constructs the actual least strict stable compatible pair extensions.
Successive left and right restrictions preserve a genuine reflexive
bridge and its entire diagonal.  Both resulting projections are proved
least among all strict compatible stable extensions.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def bridgeLeftRestriction (B : Set ((D × D) × (D × D))) (ω : Set (D × D)) :
    Set ((D × D) × (D × D)) := {p | p ∈ B ∧ p.1 ∈ ω}

theorem bridgeLeftRestriction_projection {B : Set ((D × D) × (D × D))}
    {ω : Set (D × D)} (hin : ω ⊆ Prod.fst '' B) :
    Prod.fst '' bridgeLeftRestriction B ω = ω := by
  ext p
  rw [mem_leftProjection_iff]
  constructor
  · rintro ⟨q, _, hp⟩; exact hp
  · intro hp
    obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp (hin hp)
    exact ⟨q, hq, hp⟩

theorem IsBridge.leftRestriction {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    {ω : Set (D × D)} (hω : CompatibleRelation w w ω)
    (hstable : StableBinary (congruencePairs c) ω) (hstrict : congruencePairs c ⊂ ω)
    (hin : ω ⊆ Prod.fst '' B) : IsBridge c d (bridgeLeftRestriction B ω) := by
  have hrefN : BridgeReflexive (bridgeLeftRestriction B ω) :=
    fun a => ⟨href a, hstrict.le (c.setoid.refl a)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact ⟨hB.compatible a b (fun j => (hab j).1),
      hω (fun j => (a j).1) (fun j => (a j).2) (fun j => (hab j).2)⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab
    exact ⟨hB.left_stable _ _ _ _ _ _ ha₁ ha₂ hab.1,
      hstable.2 a₁' a₂ a₂' ha₂ (hstable.1 a₁ a₂ a₁' ha₁ hab.2)⟩
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab
    exact ⟨hB.right_stable _ _ _ _ _ _ hb₁ hb₂ hab.1, hab.2⟩
  · rw [bridgeLeftRestriction_projection hin]
    exact hstrict
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      exact ⟨((a, a), (a, b)),
        ⟨hB.right_stable _ _ _ _ _ _ (d.setoid.refl a) hab (href a),
          hstrict.le (c.setoid.refl a)⟩, rfl⟩
    · obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hstrict
      obtain ⟨q, hpq⟩ := mem_leftProjection_iff.mp (hin hp)
      have hnotd : ¬d.setoid.r q.1 q.2 := fun h =>
        hpnot ((hB.matching _ _ _ _ hpq).mpr h)
      intro heq
      have hmem : q ∈ Prod.snd '' bridgeLeftRestriction B ω := ⟨(p, q), ⟨hpq, hp⟩, rfl⟩
      exact hnotd ((Eq.to_iff (congrArg (fun R => q ∈ R) heq)).mpr hmem)
  · intro a₁ a₂ b₁ b₂ hab
    exact hB.matching _ _ _ _ hab.1

theorem bridgeLeftRestriction_reflexive {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (href : BridgeReflexive B)
    {ω : Set (D × D)} (hω : congruencePairs c ⊆ ω) :
    BridgeReflexive (bridgeLeftRestriction B ω) := fun a => ⟨href a, hω (c.setoid.refl a)⟩

theorem bridgeLeftRestriction_diagonal {c : OperationCongruence w}
    (B : Set ((D × D) × (D × D))) {ω : Set (D × D)} (hω : congruencePairs c ⊆ ω) :
    bridgeDiagonal (bridgeLeftRestriction B ω) = bridgeDiagonal B := by
  ext p
  exact ⟨fun h => h.1, fun h => ⟨h, hω (c.setoid.refl p.1)⟩⟩

/-- Both projections are actual least stable compatible strict extensions.
The entire original diagonal and all cross-coordinate restrictions survive. -/
theorem IsBridge.exists_least_projection_restriction [Finite D]
    {c d : OperationCongruence w} (hc : IsIrreducibleCongruence c)
    (hd : IsIrreducibleCongruence d)
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B) :
    ∃ N : Set ((D × D) × (D × D)), IsBridge c d N ∧ BridgeReflexive N ∧
      N ⊆ B ∧ bridgeDiagonal N = bridgeDiagonal B ∧
      (∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs c) δ →
        congruencePairs c ⊂ δ → Prod.fst '' N ⊆ δ) ∧
      (∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
        congruencePairs d ⊂ δ → Prod.snd '' N ⊆ δ) := by
  obtain ⟨ωc, hωc, hstablec, hstrictc, hleastc⟩ := hc.exists_cover
  obtain ⟨ωd, hωd, hstabled, hstrictd, hleastd⟩ := hd.exists_cover
  have hinc : ωc ⊆ Prod.fst '' B :=
    hleastc _ hB.leftProjection_compatible hB.leftProjection_stable hB.left_projection
  let M := bridgeLeftRestriction B ωc
  have hM : IsBridge c d M := hB.leftRestriction href hωc hstablec hstrictc hinc
  have hrefM : BridgeReflexive M := bridgeLeftRestriction_reflexive href hstrictc.le
  have hind : ωd ⊆ Prod.fst '' flipRelation M :=
    hleastd _ hM.flip.leftProjection_compatible hM.flip.leftProjection_stable hM.flip.left_projection
  let N := flipRelation (bridgeLeftRestriction (flipRelation M) ωd)
  have hN : IsBridge c d N :=
    (hM.flip.leftRestriction hrefM.flip hωd hstabled hstrictd hind).flip
  have hrefN : BridgeReflexive N :=
    (bridgeLeftRestriction_reflexive hrefM.flip hstrictd.le).flip
  have hNM : N ⊆ M := fun _ h => h.1
  have hMB : M ⊆ B := fun _ h => h.1
  have hleft : Prod.fst '' N = ωc := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hp
      exact (hNM hq).2
    · exact hleastc _ hN.leftProjection_compatible hN.leftProjection_stable hN.left_projection
  have hright : Prod.snd '' N = ωd := by
    rw [rightProjection_flip, bridgeLeftRestriction_projection hind]
  refine ⟨N, hN, hrefN, hNM.trans hMB, ?_, ?_, ?_⟩
  · rw [bridgeDiagonal_flip, bridgeLeftRestriction_diagonal _ hstrictd.le,
      bridgeDiagonal_flip]
    change bridgeDiagonal M = bridgeDiagonal B
    exact bridgeLeftRestriction_diagonal _ hstrictc.le
  · intro δ hδ hstable hstrict
    rw [hleft]
    exact hleastc δ hδ hstable hstrict
  · intro δ hδ hstable hstrict
    rw [hright]
    exact hleastd δ hδ hstable hstrict

end ImpDichotomy.CSP.Relations

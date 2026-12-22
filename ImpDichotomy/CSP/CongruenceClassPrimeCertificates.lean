import ImpDichotomy.CSP.TrimmedBridges

/-!
# Prime certificates inside one right-congruence class of a bridge

Restricting the two left coordinates to a subuniverse lying in one right
congruence class, then self-composing through a common right pair, gives
an actual full-diagonal self-bridge.  One actual left-projection
noncongruence pair proves strictness.  Finite minimization and the proved
prime bridge theorem then construct the local prime certificate used in
Zhuk Lemma 8.18.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def classSelfBridge (B : Set ((D × D) × (D × D))) (A : Set D) :
    Set ((A × A) × (A × A)) :=
  {p | ∃ q : D × D,
    ((p.1.1.val, p.1.2.val), q) ∈ B ∧ ((p.2.1.val, p.2.2.val), q) ∈ B}

theorem classSelfBridge_leftProjection (B : Set ((D × D) × (D × D))) (A : Set D) :
    Prod.fst '' classSelfBridge B A = restrictedPairRelation A (Prod.fst '' B) := by
  ext p
  rw [mem_leftProjection_iff]
  constructor
  · rintro ⟨p', q, hp, _⟩
    exact mem_leftProjection_iff.mpr ⟨q, hp⟩
  · intro hp
    obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hp
    exact ⟨p, q, hq, hq⟩

theorem classSelfBridge_rightProjection (B : Set ((D × D) × (D × D))) (A : Set D) :
    Prod.snd '' classSelfBridge B A = restrictedPairRelation A (Prod.fst '' B) := by
  ext p
  rw [mem_rightProjection_iff]
  constructor
  · rintro ⟨p', q, _, hp⟩
    exact mem_leftProjection_iff.mpr ⟨q, hp⟩
  · intro hp
    obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hp
    exact ⟨p, q, hq, hq⟩

theorem classSelfBridge_pairReflexive (B : Set ((D × D) × (D × D))) (A : Set D) :
    PairReflexive (classSelfBridge B A) := by
  intro p hp
  rw [classSelfBridge_leftProjection] at hp
  obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hp
  exact ⟨q, hq, hq⟩

theorem IsBridge.classSelfBridge {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    {A : Set D} (hA : IsSubuniverse w A)
    (hdiff : ∃ a b : A, (a.val, b.val) ∈ Prod.fst '' B ∧ ¬c.setoid.r a.val b.val) :
    IsBridge (restrictedCongruence c hA) (restrictedCongruence c hA) (classSelfBridge B A) := by
  have hstrict : congruencePairs (restrictedCongruence c hA) ⊂
      restrictedPairRelation A (Prod.fst '' B) := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨fun p hp => hB.left_projection.le hp, ?_⟩
    obtain ⟨a, b, hab, hnot⟩ := hdiff
    intro heq
    exact hnot ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mpr hab)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    choose q hq₁ hq₂ using hab
    exact ⟨Algebra.productOperation w w q,
      hB.compatible (fun j => subtypePair A (a j)) q hq₁,
      hB.compatible (fun j => subtypePair A (b j)) q hq₂⟩
  · rintro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ ⟨q, hq₁, hq₂⟩
    exact ⟨q, hB.left_stable _ _ _ _ _ _ ha₁ ha₂ hq₁, hq₂⟩
  · rintro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ ⟨q, hq₁, hq₂⟩
    exact ⟨q, hq₁, hB.left_stable _ _ _ _ _ _ hb₁ hb₂ hq₂⟩
  · rw [classSelfBridge_leftProjection]; exact hstrict
  · rw [classSelfBridge_rightProjection]; exact hstrict
  · rintro a₁ a₂ b₁ b₂ ⟨q, hq₁, hq₂⟩
    exact (hB.matching _ _ _ _ hq₁).trans (hB.matching _ _ _ _ hq₂).symm

theorem classSelfBridge_diagonal_full {d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (href : BridgeReflexive B)
    (hdiag : congruencePairs d ⊆ bridgeDiagonal B)
    {A : Set D} (hclass : ∀ a b : A, d.setoid.r a.val b.val) :
    bridgeDiagonal (classSelfBridge B A) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  have hba : ((b.val, b.val), (a.val, a.val)) ∈ B :=
    hdiag (show (b.val, a.val) ∈ congruencePairs d from hclass b a)
  exact ⟨(a.val, a.val), href a.val, hba⟩

/-- The local prime certificate is constructed from the original bridge;
no self-bridge, minimal relation, or certificate is supplied as a premise. -/
theorem exists_class_prime_certificate [Finite D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : congruencePairs d ⊆ bridgeDiagonal B)
    {A : Set D} (hA : IsSubuniverse w A)
    (hclass : ∀ a b : A, d.setoid.r a.val b.val)
    (hdiff : ∃ a b : A, (a.val, b.val) ∈ Prod.fst '' B ∧ ¬c.setoid.r a.val b.val) :
    ∃ ω : Set (A × A),
      ω ⊆ restrictedPairRelation A (Prod.fst '' B) ∧
      IsMinimalStableExtension (restrictedCongruence c hA) ω ∧
      Nonempty (PrimePairCertificate (restrictedCongruence c hA) ω) := by
  let N := classSelfBridge B A
  have hN := hB.classSelfBridge hA hdiff
  have hNfull : bridgeDiagonal N = Set.univ := classSelfBridge_diagonal_full href hdiag hclass
  have hNpair : PairReflexive N := classSelfBridge_pairReflexive B A
  obtain ⟨ω, hωin, hω⟩ := exists_minimal_stable_extension_below (restrictedCongruence c hA)
    (Prod.fst '' N) hN.leftProjection_compatible hN.leftProjection_stable hN.left_projection
  have htrim := trimmedBridge_isBridge hN hNpair hω hωin
  have htrimfull := trimmedBridge_diagonal_full hNfull hω.strict.le
  have hminimal : IsMinimalStableExtension (restrictedCongruence c hA)
      (Prod.fst '' trimmedBridge N ω) := by
    rw [trimmedBridge_leftProjection hNpair hωin]
    exact hω
  obtain ⟨C⟩ := primePairCertificate_of_full_bridge
    (restrictedOperation_isSpecialWeakNearUnanimity hA hw) hk htrim htrimfull hminimal
  rw [trimmedBridge_leftProjection hNpair hωin] at C
  rw [classSelfBridge_leftProjection] at hωin
  exact ⟨ω, hωin, hω, ⟨C⟩⟩

end ImpDichotomy.CSP.Relations

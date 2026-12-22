import ImpDichotomy.CSP.BridgePrimeCertificateLifting

/-!
# Actual restricted minimal bridges on smaller subuniverses

Restriction of a normalized bridge to a subuniverse and a minimal stable
pair extension is again a normalized full-diagonal bridge.  Both
projections are proved equal to the chosen actual smaller extension.
This constructs the smaller inputs for the induction in Theorem 8.17.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def restrictedCongruence (c : OperationCongruence w) {A : Set D}
    (hA : IsSubuniverse w A) : OperationCongruence (restrictedOperation hA) where
  setoid := ⟨fun a b => c.setoid.r a.val b.val,
    ⟨fun a => c.setoid.refl a.val, fun h => c.setoid.symm h, fun h h' => c.setoid.trans h h'⟩⟩
  compatible := fun a b hab => c.compatible (fun r => (a r).val) (fun r => (b r).val) hab

def subtypePair (A : Set D) (p : A × A) : D × D := (p.1.val, p.2.val)

def restrictedPairRelation (A : Set D) (ω : Set (D × D)) : Set (A × A) :=
  subtypePair A ⁻¹' ω

theorem restrictedPairRelation_compatible {A : Set D} (hA : IsSubuniverse w A)
    {ω : Set (D × D)} (hω : CompatibleRelation w w ω) :
    CompatibleRelation (restrictedOperation hA) (restrictedOperation hA) (restrictedPairRelation A ω) := by
  intro a b hab
  exact hω (fun r => (a r).val) (fun r => (b r).val) hab

theorem restrictedPairRelation_stable {A : Set D} (hA : IsSubuniverse w A)
    (c : OperationCongruence w) {ω : Set (D × D)} (hω : StableBinary (congruencePairs c) ω) :
    StableBinary (congruencePairs (restrictedCongruence c hA)) (restrictedPairRelation A ω) := by
  constructor
  · intro a b a' haa' hab
    exact hω.1 a.val b.val a'.val haa' hab
  · intro a b b' hbb' hab
    exact hω.2 a.val b.val b'.val hbb' hab

def restrictedBridge (A : Set D) (B : Set ((D × D) × (D × D))) (ω : Set (A × A)) :
    Set ((A × A) × (A × A)) :=
  {p | (subtypePair A p.1, subtypePair A p.2) ∈ B ∧ p.1 ∈ ω ∧ p.2 ∈ ω}

theorem restrictedBridge_leftProjection {A : Set D} {B : Set ((D × D) × (D × D))}
    (hpair : PairReflexive B) {ω : Set (A × A)}
    (hin : ω ⊆ restrictedPairRelation A (Prod.fst '' B)) :
    Prod.fst '' restrictedBridge A B ω = ω := by
  ext p
  rw [mem_leftProjection_iff]
  constructor
  · rintro ⟨q, _, hp, _⟩
    exact hp
  · intro hp
    exact ⟨p, hpair _ (hin hp), hp, hp⟩

theorem restrictedBridge_rightProjection {A : Set D} {B : Set ((D × D) × (D × D))}
    (hpair : PairReflexive B) {ω : Set (A × A)}
    (hin : ω ⊆ restrictedPairRelation A (Prod.fst '' B)) :
    Prod.snd '' restrictedBridge A B ω = ω := by
  ext p
  rw [mem_rightProjection_iff]
  constructor
  · rintro ⟨q, _, _, hp⟩
    exact hp
  · intro hp
    exact ⟨p, hpair _ (hin hp), hp, hp⟩

theorem restrictedBridge_isBridge {A : Set D} (hA : IsSubuniverse w A)
    {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hpair : PairReflexive B)
    {ω : Set (A × A)} (hω : IsMinimalStableExtension (restrictedCongruence c hA) ω)
    (hin : ω ⊆ restrictedPairRelation A (Prod.fst '' B)) :
    IsBridge (restrictedCongruence c hA) (restrictedCongruence c hA) (restrictedBridge A B ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine ⟨?_, hω.compatible (fun r => (a r).1) (fun r => (a r).2) (fun r => (hab r).2.1),
      hω.compatible (fun r => (b r).1) (fun r => (b r).2) (fun r => (hab r).2.2)⟩
    exact hB.compatible (fun r => subtypePair A (a r)) (fun r => subtypePair A (b r))
      (fun r => (hab r).1)
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab
    refine ⟨hB.left_stable a₁.val a₂.val a₁'.val a₂'.val b₁.val b₂.val ha₁ ha₂ hab.1, ?_, hab.2.2⟩
    exact hω.stable.2 a₁' a₂ a₂' ha₂ (hω.stable.1 a₁ a₂ a₁' ha₁ hab.2.1)
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab
    refine ⟨hB.right_stable a₁.val a₂.val b₁.val b₂.val b₁'.val b₂'.val hb₁ hb₂ hab.1,
      hab.2.1, ?_⟩
    exact hω.stable.2 b₁' b₂ b₂' hb₂ (hω.stable.1 b₁ b₂ b₁' hb₁ hab.2.2)
  · rw [restrictedBridge_leftProjection hpair hin]
    exact hω.strict
  · rw [restrictedBridge_rightProjection hpair hin]
    exact hω.strict
  · intro a₁ a₂ b₁ b₂ hab
    exact hB.matching a₁.val a₂.val b₁.val b₂.val hab.1

theorem restrictedBridge_diagonal_full {A : Set D} {c : OperationCongruence w}
    (hA : IsSubuniverse w A) {B : Set ((D × D) × (D × D))}
    (hfull : bridgeDiagonal B = Set.univ) {ω : Set (A × A)}
    (hω : IsMinimalStableExtension (restrictedCongruence c hA) ω) :
    bridgeDiagonal (restrictedBridge A B ω) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  refine ⟨?_, hω.strict.le (c.setoid.refl a.val), hω.strict.le (c.setoid.refl b.val)⟩
  exact (Eq.to_iff (congrArg (fun R => (a.val, b.val) ∈ R) hfull)).mpr (Set.mem_univ _)

theorem restrictedBridge_pairReflexive {A : Set D} {B : Set ((D × D) × (D × D))}
    (hpair : PairReflexive B) {ω : Set (A × A)}
    (hin : ω ⊆ restrictedPairRelation A (Prod.fst '' B)) :
    PairReflexive (restrictedBridge A B ω) := by
  intro p hp
  rw [restrictedBridge_leftProjection hpair hin] at hp
  exact ⟨hpair _ (hin hp), hp, hp⟩

end ImpDichotomy.CSP.Relations

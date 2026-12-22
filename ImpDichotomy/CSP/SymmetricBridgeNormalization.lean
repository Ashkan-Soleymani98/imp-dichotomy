import ImpDichotomy.CSP.ReflexiveBridges

/-!
# Symmetric bridge normalization

The normalization `B ; B^-1` from Zhuk Theorem 8.17 is an actual bridge
without an irreducibility assumption.  Its two projections are the original
left projection, it contains every diagonal pair of that projection, and
it is symmetric.  A full bridge diagonal remains full.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ}

def bridgeSymmetrization (B : Set ((D × D) × (E × E))) : Set ((D × D) × (D × D)) :=
  relationCompose B (flipRelation B)

def PairReflexive (B : Set ((D × D) × (D × D))) : Prop :=
  ∀ p ∈ Prod.fst '' B, (p, p) ∈ B

theorem bridgeSymmetrization_symmetric (B : Set ((D × D) × (E × E))) :
    flipRelation (bridgeSymmetrization B) = bridgeSymmetrization B := by
  ext p
  constructor
  · rintro ⟨q, h₁, h₂⟩
    exact ⟨q, h₂, h₁⟩
  · rintro ⟨q, h₁, h₂⟩
    exact ⟨q, h₂, h₁⟩

theorem bridgeSymmetrization_leftProjection (B : Set ((D × D) × (E × E))) :
    Prod.fst '' bridgeSymmetrization B = Prod.fst '' B := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, r, hpr, _⟩ := mem_leftProjection_iff.mp hp
    exact mem_leftProjection_iff.mpr ⟨r, hpr⟩
  · intro hp
    obtain ⟨q, hpq⟩ := mem_leftProjection_iff.mp hp
    exact mem_leftProjection_iff.mpr ⟨p, q, hpq, hpq⟩

theorem bridgeSymmetrization_rightProjection (B : Set ((D × D) × (E × E))) :
    Prod.snd '' bridgeSymmetrization B = Prod.fst '' B := by
  rw [← leftProjection_flip, bridgeSymmetrization_symmetric, bridgeSymmetrization_leftProjection]

theorem bridgeSymmetrization_pairReflexive (B : Set ((D × D) × (E × E))) :
    PairReflexive (bridgeSymmetrization B) := by
  intro p hp
  rw [bridgeSymmetrization_leftProjection] at hp
  obtain ⟨q, hpq⟩ := mem_leftProjection_iff.mp hp
  exact ⟨q, hpq, hpq⟩

theorem IsBridge.symmetrization
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {c : OperationCongruence tD} {d : OperationCongruence tE}
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    IsBridge c c (bridgeSymmetrization B) := by
  refine ⟨hB.compatible.compose hB.compatible.flip, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hmem
    obtain ⟨q, h₁, h₂⟩ := hmem
    exact ⟨q, hB.left_stable a₁ a₂ a₁' a₂' q.1 q.2 ha₁ ha₂ h₁, h₂⟩
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hmem
    obtain ⟨q, h₁, h₂⟩ := hmem
    exact ⟨q, h₁, hB.left_stable b₁ b₂ b₁' b₂' q.1 q.2 hb₁ hb₂ h₂⟩
  · rw [bridgeSymmetrization_leftProjection]
    exact hB.left_projection
  · rw [bridgeSymmetrization_rightProjection]
    exact hB.left_projection
  · intro a₁ a₂ b₁ b₂ hmem
    obtain ⟨q, h₁, h₂⟩ := hmem
    exact (hB.matching a₁ a₂ q.1 q.2 h₁).trans (hB.matching b₁ b₂ q.1 q.2 h₂).symm

theorem IsBridge.symmetrization_reflexive
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {c : OperationCongruence tD} {d : OperationCongruence tE}
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    BridgeReflexive (bridgeSymmetrization B) := by
  intro a
  obtain ⟨b, hb⟩ := hB.diagonal_subdirect.1 a
  exact ⟨(b, b), hb, hb⟩

theorem bridgeSymmetrization_diagonal_full {B : Set ((D × D) × (D × D))}
    (hfull : bridgeDiagonal B = Set.univ) :
    bridgeDiagonal (bridgeSymmetrization B) = Set.univ := by
  have hmem (a b : D) : ((a, a), (b, b)) ∈ B :=
    (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hfull)).mpr (Set.mem_univ _)
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  exact ⟨(a, a), hmem a a, hmem b a⟩

end ImpDichotomy.CSP.Relations

import ImpDichotomy.CSP.BridgeComposition

/-!
# Reflexive bridges and reversal

The reflexive self-bridge exists for every proper actual congruence.  Bridge
reversal and composition retain reflexivity.  These supply the concrete
competitors used to prove optimal bridge diagonals are congruences.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ}

def BridgeReflexive (B : Set ((D × D) × (D × D))) : Prop :=
  ∀ a : D, ((a, a), (a, a)) ∈ B

theorem bridgeDiagonal_flip (B : Set ((D × D) × (E × E))) :
    bridgeDiagonal (flipRelation B) = flipRelation (bridgeDiagonal B) := rfl

theorem leftProjection_flip (B : Set (D × E)) :
    Prod.fst '' flipRelation B = Prod.snd '' B := by
  ext p
  rw [mem_leftProjection_iff, mem_rightProjection_iff]
  rfl

theorem rightProjection_flip (B : Set (D × E)) :
    Prod.snd '' flipRelation B = Prod.fst '' B := by
  ext p
  rw [mem_leftProjection_iff, mem_rightProjection_iff]
  rfl

theorem IsBridge.flip
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {c : OperationCongruence tD} {d : OperationCongruence tE}
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    IsBridge d c (flipRelation B) := by
  refine ⟨hB.compatible.flip, ?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂ b₁' b₂' a₁ a₂ hb₁ hb₂ hmem
    exact hB.right_stable a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hmem
  · intro b₁ b₂ a₁ a₂ a₁' a₂' ha₁ ha₂ hmem
    exact hB.left_stable a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hmem
  · rw [leftProjection_flip]
    exact hB.right_projection
  · rw [rightProjection_flip]
    exact hB.left_projection
  · intro b₁ b₂ a₁ a₂ hmem
    exact (hB.matching a₁ a₂ b₁ b₂ hmem).symm

theorem BridgeReflexive.flip {B : Set ((D × D) × (D × D))}
    (hB : BridgeReflexive B) : BridgeReflexive (flipRelation B) := hB

theorem BridgeReflexive.compose {B C : Set ((D × D) × (D × D))}
    (hB : BridgeReflexive B) (hC : BridgeReflexive C) :
    BridgeReflexive (relationCompose B C) := fun a => ⟨(a, a), hB a, hC a⟩

theorem BridgeReflexive.diagonal {B : Set ((D × D) × (D × D))}
    (hB : BridgeReflexive B) (a : D) : (a, a) ∈ bridgeDiagonal B := hB a

def selfBridge {t : (Fin k → D) → D} (c : OperationCongruence t) :
    Set ((D × D) × (D × D)) :=
  {p | c.setoid.r p.1.1 p.2.1 ∧ c.setoid.r p.1.2 p.2.2}

theorem selfBridge_reflexive {t : (Fin k → D) → D} (c : OperationCongruence t) :
    BridgeReflexive (selfBridge c) := fun a => ⟨c.setoid.refl a, c.setoid.refl a⟩

/-- The actual reflexive self-bridge from Zhuk's Remark 4. -/
theorem selfBridge_isBridge {t : (Fin k → D) → D} (c : OperationCongruence t)
    (hc : congruencePairs c ≠ Set.univ) : IsBridge c c (selfBridge c) := by
  have hout : ∃ p : D × D, p ∉ congruencePairs c := by
    by_contra h
    push_neg at h
    exact hc (Set.eq_univ_of_forall h)
  obtain ⟨p, hp⟩ := hout
  have hmem : (p, p) ∈ selfBridge c := ⟨c.setoid.refl p.1, c.setoid.refl p.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact ⟨c.compatible (fun i => (a i).1) (fun i => (b i).1) (fun i => (hab i).1),
      c.compatible (fun i => (a i).2) (fun i => (b i).2) (fun i => (hab i).2)⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab
    exact ⟨c.setoid.trans (c.setoid.symm ha₁) hab.1,
      c.setoid.trans (c.setoid.symm ha₂) hab.2⟩
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab
    exact ⟨c.setoid.trans hab.1 hb₁, c.setoid.trans hab.2 hb₂⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro q _
      exact mem_leftProjection_iff.mpr ⟨q, c.setoid.refl q.1, c.setoid.refl q.2⟩
    · intro heq
      exact hp ((Eq.to_iff (congrArg (fun T => p ∈ T) heq)).mpr
        (mem_leftProjection_iff.mpr ⟨p, hmem⟩))
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro q _
      exact mem_rightProjection_iff.mpr ⟨q, c.setoid.refl q.1, c.setoid.refl q.2⟩
    · intro heq
      exact hp ((Eq.to_iff (congrArg (fun T => p ∈ T) heq)).mpr
        (mem_rightProjection_iff.mpr ⟨p, hmem⟩))
  · intro a₁ a₂ b₁ b₂ hab
    constructor
    · intro ha
      exact c.setoid.trans (c.setoid.symm hab.1) (c.setoid.trans ha hab.2)
    · intro hb
      exact c.setoid.trans hab.1 (c.setoid.trans hb (c.setoid.symm hab.2))

end ImpDichotomy.CSP.Relations

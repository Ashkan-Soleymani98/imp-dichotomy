import ImpDichotomy.CSP.PointedRelationRectangles
import ImpDichotomy.CSP.FullBridgePolynomialObstruction

/-!
# Exact first and third coordinate forks of a bridge

The tuple calculation from the pointed-identity theorem proves both fork
equalities in Zhuk Lemma 8.18.  The relation remains the original actual
four-coordinate bridge; its constant tuples come from reflexivity.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def bridgeFirstFork (B : Set ((D × D) × (D × D))) : Set (D × D) :=
  {p | ∃ a₂ b₁ b₂ : D, ((p.1, a₂), (b₁, b₂)) ∈ B ∧ ((p.2, a₂), (b₁, b₂)) ∈ B}

def bridgeThirdFork (B : Set ((D × D) × (D × D))) : Set (D × D) :=
  {p | ∃ a₁ a₂ b₂ : D, ((a₁, a₂), (p.1, b₂)) ∈ B ∧ ((a₁, a₂), (p.2, b₂)) ∈ B}

theorem bridgeFirstFork_eq_coordinateFork (B : Set ((D × D) × (D × D))) :
    bridgeFirstFork B = coordinateFork (bridgeTupleRelation B) (0 : Fin 4) := by
  ext p
  constructor
  · rintro ⟨a₂, b₁, b₂, ha, hb⟩
    refine ⟨![p.1, a₂, b₁, b₂], ha, rfl, ?_⟩
    simpa [bridgeTupleRelation] using hb
  · rintro ⟨a, ha, hai, hb⟩
    refine ⟨a 1, a 2, a 3, ?_, ?_⟩
    · change ((a 0, a 1), (a 2, a 3)) ∈ B at ha
      rwa [hai] at ha
    · simpa [bridgeTupleRelation] using hb

theorem bridgeThirdFork_eq_coordinateFork (B : Set ((D × D) × (D × D))) :
    bridgeThirdFork B = coordinateFork (bridgeTupleRelation B) (2 : Fin 4) := by
  ext p
  constructor
  · rintro ⟨a₁, a₂, b₂, ha, hb⟩
    refine ⟨![a₁, a₂, p.1, b₂], ha, rfl, ?_⟩
    simpa [bridgeTupleRelation] using hb
  · rintro ⟨a, ha, hai, hb⟩
    refine ⟨a 0, a 1, a 3, ?_, ?_⟩
    · change ((a 0, a 1), (a 2, a 3)) ∈ B at ha
      rwa [hai] at ha
    · simpa [bridgeTupleRelation] using hb


def BridgeTuplePointedIdentities (c : OperationCongruence w)
    (B : Set ((D × D) × (D × D))) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → ¬c.setoid.r a₁ a₂ →
    (∀ i : Fin k, ∀ y : D, pointed w i a₁ y = y) ∧
    (∀ i : Fin k, ∀ y : D, pointed w i a₂ y = y) ∧
    (∀ i : Fin k, ∀ y : D, pointed w i b₁ y = y) ∧
    (∀ i : Fin k, ∀ y : D, pointed w i b₂ y = y)

private theorem tupleRelation_closed {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) :
    IsSubuniverse (powerOperation w) (bridgeTupleRelation B) := by
  intro a ha
  exact hB.compatible (fun j => (a j 0, a j 1)) (fun j => (a j 2, a j 3)) ha

theorem bridgeFirstFork_eq_of_pointed (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B) (hpointed : BridgeTuplePointedIdentities c B) :
    bridgeFirstFork B = congruencePairs c := by
  ext p
  constructor
  · rintro ⟨a₂, b₁, b₂, ha, hb⟩
    by_cases hc : c.setoid.r p.1 a₂
    · have hd := (hB.matching _ _ _ _ ha).mp hc
      exact c.setoid.trans hc (c.setoid.symm ((hB.matching _ _ _ _ hb).mpr hd))
    · have hp := hpointed _ _ _ _ ha hc
      have hrepair := coordinate_repair_of_pointed_identities hk (tupleRelation_closed hB)
        (a := (![p.1, a₂, b₁, b₂] : Fin 4 → D))
        (b := (![p.2, a₂, b₁, b₂] : Fin 4 → D)) ha hb 0 p.1 rfl (href p.1)
        (by intro y hy; fin_cases y <;> simp_all)
        (by intro y i z; fin_cases y
            · exact hp.1 i z
            · exact hp.2.1 i z
            · exact hp.2.2.1 i z
            · exact hp.2.2.2 i z)
      have hnew : ((p.2, p.1), (p.1, p.1)) ∈ B := by
        simpa [bridgeTupleRelation] using hrepair
      exact c.setoid.symm ((hB.matching _ _ _ _ hnew).mpr (d.setoid.refl p.1))
  · intro hp
    exact ⟨p.1, p.1, p.1, href p.1,
      hB.left_stable _ _ _ _ _ _ hp (c.setoid.refl p.1) (href p.1)⟩

theorem bridgeThirdFork_eq_of_pointed (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B) (hpointed : BridgeTuplePointedIdentities c B) :
    bridgeThirdFork B = congruencePairs d := by
  ext p
  constructor
  · rintro ⟨a₁, a₂, b₂, ha, hb⟩
    by_cases hd : d.setoid.r p.1 b₂
    · have hc := (hB.matching _ _ _ _ ha).mpr hd
      exact d.setoid.trans hd (d.setoid.symm ((hB.matching _ _ _ _ hb).mp hc))
    · have hc : ¬c.setoid.r a₁ a₂ := fun h => hd ((hB.matching _ _ _ _ ha).mp h)
      have hp := hpointed _ _ _ _ ha hc
      have hrepair := coordinate_repair_of_pointed_identities hk (tupleRelation_closed hB)
        (a := (![a₁, a₂, p.1, b₂] : Fin 4 → D))
        (b := (![a₁, a₂, p.2, b₂] : Fin 4 → D)) ha hb 2 p.1 rfl (href p.1)
        (by intro y hy; fin_cases y <;> simp_all)
        (by intro y i z; fin_cases y
            · exact hp.1 i z
            · exact hp.2.1 i z
            · exact hp.2.2.1 i z
            · exact hp.2.2.2 i z)
      have hnew : ((p.1, p.1), (p.2, p.1)) ∈ B := by
        simpa [bridgeTupleRelation] using hrepair
      exact d.setoid.symm ((hB.matching _ _ _ _ hnew).mp (c.setoid.refl p.1))
  · intro hp
    exact ⟨p.1, p.1, p.1, href p.1,
      hB.right_stable _ _ _ _ _ _ hp (d.setoid.refl p.1) (href p.1)⟩

end ImpDichotomy.CSP.Relations

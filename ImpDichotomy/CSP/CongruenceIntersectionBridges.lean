import ImpDichotomy.CSP.AdjacentCongruences

/-!
# Bridges from congruence intersections

Zhuk Lemma 8.19: if two congruences have the same intersection with a
third, and that third congruence is not included in the first, an explicit
pp relation is a reflexive bridge between them.  Compatibility, stability,
matching, and both strict projections are proved for the constructed
relation; no adjacency or bridge is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def intersectionBridge (σ c d : OperationCongruence w) : Set ((D × D) × (D × D)) :=
  {p | ∃ z₁ z₂ : D, c.setoid.r p.1.1 z₁ ∧ d.setoid.r z₁ p.2.1 ∧
    c.setoid.r p.1.2 z₂ ∧ d.setoid.r z₂ p.2.2 ∧ σ.setoid.r z₁ z₂}

theorem intersectionBridge_compatible (σ c d : OperationCongruence w) :
    CompatibleRelation (Algebra.productOperation w w) (Algebra.productOperation w w)
      (intersectionBridge σ c d) := by
  classical
  intro a b hab
  choose z₁ z₂ hc₁ hd₁ hc₂ hd₂ hσ using hab
  exact ⟨w z₁, w z₂,
    c.compatible (fun j => (a j).1) z₁ hc₁,
    d.compatible z₁ (fun j => (b j).1) hd₁,
    c.compatible (fun j => (a j).2) z₂ hc₂,
    d.compatible z₂ (fun j => (b j).2) hd₂,
    σ.compatible z₁ z₂ hσ⟩

theorem intersectionBridge_reflexive (σ c d : OperationCongruence w) :
    BridgeReflexive (intersectionBridge σ c d) := by
  intro a
  exact ⟨a, a, c.setoid.refl a, d.setoid.refl a,
    c.setoid.refl a, d.setoid.refl a, σ.setoid.refl a⟩

theorem intersectionBridge_isBridge (σ c d : OperationCongruence w)
    (hinter : ∀ a b : D, σ.setoid.r a b → (c.setoid.r a b ↔ d.setoid.r a b))
    (hstrict : ∃ a b : D, σ.setoid.r a b ∧ ¬c.setoid.r a b) :
    IsBridge c d (intersectionBridge σ c d) := by
  obtain ⟨a, b, hab, hnot⟩ := hstrict
  have hnotd : ¬d.setoid.r a b := fun h => hnot ((hinter a b hab).mpr h)
  have hwitness : ((a, b), (a, b)) ∈ intersectionBridge σ c d :=
    ⟨a, b, c.setoid.refl a, d.setoid.refl a,
      c.setoid.refl b, d.setoid.refl b, hab⟩
  refine ⟨intersectionBridge_compatible σ c d, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hB
    obtain ⟨z₁, z₂, hc₁, hd₁, hc₂, hd₂, hσ⟩ := hB
    exact ⟨z₁, z₂, c.setoid.trans (c.setoid.symm ha₁) hc₁, hd₁,
      c.setoid.trans (c.setoid.symm ha₂) hc₂, hd₂, hσ⟩
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hB
    obtain ⟨z₁, z₂, hc₁, hd₁, hc₂, hd₂, hσ⟩ := hB
    exact ⟨z₁, z₂, hc₁, d.setoid.trans hd₁ hb₁,
      hc₂, d.setoid.trans hd₂ hb₂, hσ⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      exact ⟨((x, y), (x, x)), ⟨x, x, c.setoid.refl x, d.setoid.refl x,
        c.setoid.symm hxy, d.setoid.refl x, σ.setoid.refl x⟩, rfl⟩
    · intro heq
      have hm : (a, b) ∈ Prod.fst '' intersectionBridge σ c d := ⟨_, hwitness, rfl⟩
      exact hnot ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mpr hm)
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      exact ⟨((x, x), (x, y)), ⟨x, x, c.setoid.refl x, d.setoid.refl x,
        c.setoid.refl x, hxy, σ.setoid.refl x⟩, rfl⟩
    · intro heq
      have hm : (a, b) ∈ Prod.snd '' intersectionBridge σ c d := ⟨_, hwitness, rfl⟩
      exact hnotd ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mpr hm)
  · intro a₁ a₂ b₁ b₂ hB
    obtain ⟨z₁, z₂, hc₁, hd₁, hc₂, hd₂, hσ⟩ := hB
    constructor
    · intro hleft
      have hcz : c.setoid.r z₁ z₂ :=
        c.setoid.trans (c.setoid.symm hc₁) (c.setoid.trans hleft hc₂)
      have hdz := (hinter z₁ z₂ hσ).mp hcz
      exact d.setoid.trans (d.setoid.symm hd₁) (d.setoid.trans hdz hd₂)
    · intro hright
      have hdz : d.setoid.r z₁ z₂ := d.setoid.trans hd₁
        (d.setoid.trans hright (d.setoid.symm hd₂))
      have hcz := (hinter z₁ z₂ hσ).mpr hdz
      exact c.setoid.trans hc₁ (c.setoid.trans hcz (c.setoid.symm hc₂))

/-- Source 8.19 with literal equality of the two congruence intersections. -/
theorem adjacent_of_equal_intersections (σ c d : OperationCongruence w)
    (hinter : congruencePairs σ ∩ congruencePairs c =
      congruencePairs σ ∩ congruencePairs d)
    (hstrict : ¬congruencePairs σ ⊆ congruencePairs c) : AreAdjacent c d := by
  classical
  have hiff (a b : D) (hσ : σ.setoid.r a b) : c.setoid.r a b ↔ d.setoid.r a b := by
    constructor
    · intro hc
      have hm : (a, b) ∈ congruencePairs σ ∩ congruencePairs d :=
        (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hinter)).mp ⟨hσ, hc⟩
      exact hm.2
    · intro hd
      have hm : (a, b) ∈ congruencePairs σ ∩ congruencePairs c :=
        (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hinter)).mpr ⟨hσ, hd⟩
      exact hm.2
  have hpair : ∃ a b : D, σ.setoid.r a b ∧ ¬c.setoid.r a b := by
    by_contra hn
    apply hstrict
    rintro ⟨a, b⟩ hab
    by_contra hnot
    exact hn ⟨a, b, hab, hnot⟩
  exact ⟨intersectionBridge σ c d, intersectionBridge_isBridge σ c d hiff hpair,
    intersectionBridge_reflexive σ c d⟩

end ImpDichotomy.CSP.Relations

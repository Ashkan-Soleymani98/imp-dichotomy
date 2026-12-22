import ImpDichotomy.CSP.EpsilonRelations

/-!
# Matching and strictness of epsilon from exact original coordinate forks

A transfer pair is right-congruent exactly when its shared first-coordinate
pair is left-congruent.  Both implications use the proved exact forks,
after aligning other coordinates by actual bridge stability.  The actual
four-copy epsilon relation is consequently a genuine self-bridge.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem epsilonTransfer_matching {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hfirst : bridgeFirstFork B = congruencePairs c)
    (hthird : bridgeThirdFork B = congruencePairs d)
    {z z' u u' : D} (ht : ((z, z'), (u, u')) ∈ epsilonTransfer B) :
    d.setoid.r u u' ↔ c.setoid.r z z' := by
  obtain ⟨x, y, y', h₁, h₂⟩ := ht
  have hzx : d.setoid.r z x := hleft (show (z, x) ∈ Prod.fst '' B from ⟨_, h₁, rfl⟩)
  have hz'x : d.setoid.r z' x := hleft (show (z', x) ∈ Prod.fst '' B from ⟨_, h₂, rfl⟩)
  have hzz : d.setoid.r z z' := d.setoid.trans hzx (d.setoid.symm hz'x)
  have hyy : d.setoid.r y y' := d.setoid.trans (d.setoid.symm (hcross _ _ _ _ h₁))
    (d.setoid.trans hzz (hcross _ _ _ _ h₂))
  constructor
  · intro huu
    have h₂aligned := hB.right_stable _ _ _ _ _ _ (d.setoid.symm huu) (d.setoid.symm hyy) h₂
    have hf : (z, z') ∈ bridgeFirstFork B := ⟨x, u, y, h₁, h₂aligned⟩
    exact (Eq.to_iff (congrArg (fun R => (z, z') ∈ R) hfirst)).mp hf
  · intro hzzc
    have h₂left := hB.left_stable _ _ _ _ _ _ (c.setoid.symm hzzc) (c.setoid.refl x) h₂
    have h₂aligned := hB.right_stable _ _ _ _ _ _ (d.setoid.refl u') (d.setoid.symm hyy) h₂left
    have hf : (u, u') ∈ bridgeThirdFork B := ⟨z, x, y, h₁, h₂aligned⟩
    exact (Eq.to_iff (congrArg (fun R => (u, u') ∈ R) hthird)).mp hf

theorem epsilonRelation_matching {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hfirst : bridgeFirstFork B = congruencePairs c)
    (hthird : bridgeThirdFork B = congruencePairs d)
    (a₁ a₂ b₁ b₂ : D) (hab : ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation B) :
    d.setoid.r a₁ a₂ ↔ d.setoid.r b₁ b₂ := by
  obtain ⟨z, z', hp, hq⟩ := hab
  exact (epsilonTransfer_matching hB hcross hleft hfirst hthird hp).trans
    (epsilonTransfer_matching hB hcross hleft hfirst hthird hq).symm

theorem epsilonRelation_isBridge_of_matching {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hmatching : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation B →
      (d.setoid.r a₁ a₂ ↔ d.setoid.r b₁ b₂)) : IsBridge d d (epsilonRelation B) := by
  have hrefE := epsilonRelation_reflexive href
  obtain ⟨⟨a, b, hnot, hab⟩, _⟩ := epsilonRelation_witnesses hB href hcross hleft
  refine ⟨epsilonRelation_compatible hB, epsilonRelation_left_stable hB,
    epsilonRelation_right_stable hB, ?_, ?_, hmatching⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      exact ⟨((x, y), (x, x)), epsilonRelation_left_stable hB x x x y x x
        (d.setoid.refl x) hxy (hrefE x), rfl⟩
    · intro heq
      have hm : (a, b) ∈ Prod.fst '' epsilonRelation B := ⟨_, hab, rfl⟩
      exact hnot ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mpr hm)
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      exact ⟨((x, x), (x, y)), epsilonRelation_right_stable hB x x x x x y
        (d.setoid.refl x) hxy (hrefE x), rfl⟩
    · intro heq
      have hm : (a, b) ∈ Prod.snd '' epsilonRelation B := ⟨_, hab, rfl⟩
      exact hnot ((Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)).mpr hm)

end ImpDichotomy.CSP.Relations

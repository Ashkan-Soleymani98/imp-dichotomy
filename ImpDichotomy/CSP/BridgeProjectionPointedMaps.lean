import ImpDichotomy.CSP.BridgeCoordinateForks

/-!
# From right-projection pointed identities to exact bridge forks

Stability and symmetry of the actual right pair projection transfer its
pointed identities to every coordinate of a nonmatching bridge tuple.
The least-extension property proves the required symmetry, by comparison
with the flipped compatible stable extension.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem IsBridge.rightProjection_symmetric_of_least
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ) :
    ∀ a b : D, (a, b) ∈ Prod.snd '' B → (b, a) ∈ Prod.snd '' B := by
  have hstable := hB.rightProjection_stable
  have hflipStable : StableBinary (congruencePairs d) (flipRelation (Prod.snd '' B)) := by
    constructor
    · intro a b a' haa' hab
      exact hstable.2 b a a' haa' hab
    · intro a b b' hbb' hab
      exact hstable.1 b a b' hbb' hab
  have hstrict : congruencePairs d ⊂ flipRelation (Prod.snd '' B) := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      exact hB.right_projection.le (show (b, a) ∈ congruencePairs d from d.setoid.symm hab)
    · obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.right_projection
      intro heq
      have hflip : (p.2, p.1) ∈ flipRelation (Prod.snd '' B) := hp
      have hd : d.setoid.r p.2 p.1 :=
        (Eq.to_iff (congrArg (fun R => (p.2, p.1) ∈ R) heq)).mpr hflip
      exact hpnot (d.setoid.symm hd)
  exact fun a b hab => hleast _ hB.rightProjection_compatible.flip hflipStable hstrict hab

theorem IsBridge.tuplePointedIdentities_of_rightProjection
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hsymm : ∀ a b : D, (a, b) ∈ Prod.snd '' B → (b, a) ∈ Prod.snd '' B)
    (hpointed : ∀ a b : D, (a, b) ∈ Prod.snd '' B → ¬d.setoid.r a b →
      ∀ i : Fin k, ∀ x : D, pointed w i a x = x) : BridgeTuplePointedIdentities c B := by
  intro a₁ a₂ b₁ b₂ hab hnotc
  have hright : (b₁, b₂) ∈ Prod.snd '' B := ⟨_, hab, rfl⟩
  have hnotd : ¬d.setoid.r b₁ b₂ := fun hd => hnotc ((hB.matching _ _ _ _ hab).mpr hd)
  have ha₁b₂ := hcross _ _ _ _ hab
  have ha₁a₂ : d.setoid.r a₁ a₂ := hleft (show (a₁, a₂) ∈ Prod.fst '' B from ⟨_, hab, rfl⟩)
  have ha₂b₂ : d.setoid.r a₂ b₂ := d.setoid.trans (d.setoid.symm ha₁a₂) ha₁b₂
  have hpair₁ : (a₁, b₁) ∈ Prod.snd '' B :=
    hsymm b₁ a₁ (hB.rightProjection_stable.2 b₁ b₂ a₁ (d.setoid.symm ha₁b₂) hright)
  have hpair₂ : (a₂, b₁) ∈ Prod.snd '' B :=
    hsymm b₁ a₂ (hB.rightProjection_stable.2 b₁ b₂ a₂ (d.setoid.symm ha₂b₂) hright)
  have hnot₁ : ¬d.setoid.r a₁ b₁ := fun hd =>
    hnotd (d.setoid.trans (d.setoid.symm hd) ha₁b₂)
  have hnot₂ : ¬d.setoid.r a₂ b₁ := fun hd =>
    hnotd (d.setoid.trans (d.setoid.symm hd) ha₂b₂)
  exact ⟨hpointed a₁ b₁ hpair₁ hnot₁, hpointed a₂ b₁ hpair₂ hnot₂,
    hpointed b₁ b₂ hright hnotd,
    hpointed b₂ b₁ (hsymm _ _ hright) (fun hd => hnotd (d.setoid.symm hd))⟩

end ImpDichotomy.CSP.Relations

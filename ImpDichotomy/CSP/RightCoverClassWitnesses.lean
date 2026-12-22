import ImpDichotomy.CSP.RetractedBridges

/-!
# A concrete noncongruence pair in the required retract class

This is the irreducible-cover propagation in Zhuk Lemma 8.18.  An explicit
binary pp relation is compatible, stable, and a strict extension of the
right congruence.  The actual least right projection must be included in
it.  Applying the original polynomial retract to the resulting witnesses
gives a left-projection noncongruence pair in the right class of the
chosen retained element.  No class witness is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def rightCoverPropagation (B : Set ((D × D) × (D × D))) (d : OperationCongruence w) :
    Set (D × D) :=
  {p | ∃ a₁ a₂ b₂ : D, d.setoid.r p.1 a₁ ∧ ((a₁, a₂), (p.2, b₂)) ∈ B}

theorem rightCoverPropagation_compatible {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) :
    CompatibleRelation w w (rightCoverPropagation B d) := by
  classical
  intro x y hxy
  choose a₁ a₂ b₂ hd hab using hxy
  exact ⟨w a₁, w a₂, w b₂, d.compatible x a₁ hd,
    hB.compatible (fun j => (a₁ j, a₂ j)) (fun j => (y j, b₂ j)) hab⟩

theorem rightCoverPropagation_stable {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) :
    StableBinary (congruencePairs d) (rightCoverPropagation B d) := by
  constructor
  · rintro x y x' hxx' ⟨a₁, a₂, b₂, hxa, hab⟩
    exact ⟨a₁, a₂, b₂, d.setoid.trans (d.setoid.symm hxx') hxa, hab⟩
  · rintro x y y' hyy' ⟨a₁, a₂, b₂, hxa, hab⟩
    exact ⟨a₁, a₂, b₂, hxa,
      hB.right_stable _ _ _ _ _ _ hyy' (d.setoid.refl b₂) hab⟩

theorem IsBridge.exists_retract_class_left_pair
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : bridgeDiagonal B ⊆ congruencePairs d)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ)
    {h : D → D} (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (base partner : Set.range h)
    (hpair : (base.val, partner.val) ∈ Prod.snd '' B)
    (hnot : ¬d.setoid.r base.val partner.val) :
    ∃ a₁ a₂ : Set.range h,
      (a₁, a₂) ∈ Prod.fst '' retractBridge B h ∧
      d.setoid.r base.val a₁.val ∧ d.setoid.r base.val a₂.val ∧ ¬c.setoid.r a₁.val a₂.val := by
  let δ := rightCoverPropagation B d
  have hstrict : congruencePairs d ⊂ δ := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      exact ⟨y, y, y, hxy, href y⟩
    · obtain ⟨⟨a₁, a₂⟩, hab⟩ := mem_rightProjection_iff.mp hpair
      have hcrossPair := hcross _ _ _ _ hab
      have hn : ¬d.setoid.r a₁ base.val := fun ha =>
        hnot (d.setoid.trans (d.setoid.symm ha) hcrossPair)
      intro heq
      have hm : (a₁, base.val) ∈ δ := ⟨a₁, a₂, partner.val, d.setoid.refl a₁, hab⟩
      exact hn ((Eq.to_iff (congrArg (fun R => (a₁, base.val) ∈ R) heq)).mpr hm)
  have hδpair := hleast δ (rightCoverPropagation_compatible hB)
    (rightCoverPropagation_stable hB) hstrict hpair
  obtain ⟨a₁, a₂, b₂, hbase, hab⟩ := hδpair
  have hbaseh : d.setoid.r base.val (h a₁) := by
    have hd := hpoly.congruence d hbase
    rwa [fixed_of_mem_range hid base.property] at hd
  have hBh : ((h a₁, h a₂), (partner.val, h b₂)) ∈ B := by
    have hm := hpoly.bridge_mem hB href hab
    rwa [fixed_of_mem_range hid partner.property] at hm
  have hleftPair : d.setoid.r (h a₁) (h a₂) :=
    hleft (show (h a₁, h a₂) ∈ Prod.fst '' B from ⟨_, hBh, rfl⟩)
  have hnotc : ¬c.setoid.r (h a₁) (h a₂) := by
    intro hc
    have hd : d.setoid.r partner.val (h b₂) := (hB.matching _ _ _ _ hBh).mp hc
    have hdiagPair : (h a₁, partner.val) ∈ bridgeDiagonal B :=
      hB.right_stable _ _ _ _ _ _ (d.setoid.refl partner.val) (d.setoid.symm hd)
        (hB.left_stable _ _ _ _ _ _ (c.setoid.refl (h a₁)) (c.setoid.symm hc) hBh)
    have had : d.setoid.r (h a₁) partner.val := hdiag hdiagPair
    exact hnot (d.setoid.trans hbaseh had)
  let a₁' : Set.range h := ⟨h a₁, ⟨a₁, rfl⟩⟩
  let a₂' : Set.range h := ⟨h a₂, ⟨a₂, rfl⟩⟩
  let b₂' : Set.range h := ⟨h b₂, ⟨b₂, rfl⟩⟩
  refine ⟨a₁', a₂', ?_, hbaseh, d.setoid.trans hbaseh hleftPair, hnotc⟩
  exact ⟨((a₁', a₂'), (partner, b₂')), hBh, rfl⟩

end ImpDichotomy.CSP.Relations

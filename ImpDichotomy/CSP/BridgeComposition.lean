import ImpDichotomy.CSP.RelationBridges

/-!
# Composition of actual compatible bridges

Zhuk Lemma 6.3.  The least compatible stable cover of the middle
irreducible congruence supplies a common off-congruence pair in both
projections.  This proves the strict projection conditions of the composed
bridge.  Its diagonal is exactly the composition of the two diagonals.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E F : Type} {k : ℕ}

theorem mem_leftProjection_iff {B : Set (D × E)} {a : D} :
    a ∈ Prod.fst '' B ↔ ∃ b : E, (a, b) ∈ B := by
  constructor
  · rintro ⟨p, hp, hpa⟩
    exact ⟨p.2, hpa ▸ hp⟩
  · rintro ⟨b, hb⟩
    exact ⟨(a, b), hb, rfl⟩

theorem mem_rightProjection_iff {B : Set (D × E)} {b : E} :
    b ∈ Prod.snd '' B ↔ ∃ a : D, (a, b) ∈ B := by
  constructor
  · rintro ⟨p, hp, hpb⟩
    exact ⟨p.1, hpb ▸ hp⟩
  · rintro ⟨a, ha⟩
    exact ⟨(a, b), ha, rfl⟩

variable {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {tF : (Fin k → F) → F}
variable {c : OperationCongruence tD} {d : OperationCongruence tE} {e : OperationCongruence tF}

theorem IsBridge.leftProjection_compatible
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    CompatibleRelation tD tD (Prod.fst '' B) := by
  classical
  intro a b hab
  choose q hq using fun i => mem_leftProjection_iff.mp (hab i)
  exact mem_leftProjection_iff.mpr ⟨Algebra.productOperation tE tE q,
    hB.compatible (fun i => (a i, b i)) q hq⟩

theorem IsBridge.rightProjection_compatible
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    CompatibleRelation tE tE (Prod.snd '' B) := by
  classical
  intro a b hab
  choose q hq using fun i => mem_rightProjection_iff.mp (hab i)
  exact mem_rightProjection_iff.mpr ⟨Algebra.productOperation tD tD q,
    hB.compatible q (fun i => (a i, b i)) hq⟩

theorem IsBridge.leftProjection_stable
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    StableBinary (congruencePairs c) (Prod.fst '' B) := by
  constructor
  · intro a b a' haa' hab
    obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hab
    exact mem_leftProjection_iff.mpr ⟨q,
      hB.left_stable a b a' b q.1 q.2 haa' (c.setoid.refl b) hq⟩
  · intro a b b' hbb' hab
    obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hab
    exact mem_leftProjection_iff.mpr ⟨q,
      hB.left_stable a b a b' q.1 q.2 (c.setoid.refl a) hbb' hq⟩

theorem IsBridge.rightProjection_stable
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    StableBinary (congruencePairs d) (Prod.snd '' B) := by
  constructor
  · intro a b a' haa' hab
    obtain ⟨q, hq⟩ := mem_rightProjection_iff.mp hab
    exact mem_rightProjection_iff.mpr ⟨q,
      hB.right_stable q.1 q.2 a b a' b haa' (d.setoid.refl b) hq⟩
  · intro a b b' hbb' hab
    obtain ⟨q, hq⟩ := mem_rightProjection_iff.mp hab
    exact mem_rightProjection_iff.mpr ⟨q,
      hB.right_stable q.1 q.2 a b a b' (d.setoid.refl a) hbb' hq⟩

theorem bridgeDiagonal_compose
    {B : Set ((D × D) × (E × E))} {C : Set ((E × E) × (F × F))}
    (hB : IsBridge c d B) (hC : IsBridge d e C) :
    bridgeDiagonal (relationCompose B C) = relationCompose (bridgeDiagonal B) (bridgeDiagonal C) := by
  ext p
  constructor
  · rintro ⟨⟨b₁, b₂⟩, hBmem, hCmem⟩
    have hbb := (hB.matching p.1 p.1 b₁ b₂ hBmem).mp (c.setoid.refl p.1)
    exact ⟨b₁,
      hB.right_stable p.1 p.1 b₁ b₂ b₁ b₁ (d.setoid.refl b₁) (d.setoid.symm hbb) hBmem,
      hC.left_stable b₁ b₂ b₁ b₁ p.2 p.2 (d.setoid.refl b₁) (d.setoid.symm hbb) hCmem⟩
  · rintro ⟨b, hBmem, hCmem⟩
    exact ⟨(b, b), hBmem, hCmem⟩

/-- Lemma 6.3.  Only the middle congruence needs irreducibility for this
composition proof; the source and target remain the supplied actual
congruences. -/
theorem IsBridge.compose [Finite E]
    {B : Set ((D × D) × (E × E))} {C : Set ((E × E) × (F × F))}
    (hB : IsBridge c d B) (hC : IsBridge d e C) (hd : IsIrreducibleCongruence d) :
    IsBridge c e (relationCompose B C) := by
  obtain ⟨δ, _, _, hδ, hleast⟩ := hd.exists_cover
  obtain ⟨q, hqδ, hqnot⟩ := Set.exists_of_ssubset hδ
  have hqB := hleast _ hB.rightProjection_compatible hB.rightProjection_stable hB.right_projection hqδ
  have hqC := hleast _ hC.leftProjection_compatible hC.leftProjection_stable hC.left_projection hqδ
  obtain ⟨a, haq⟩ := mem_rightProjection_iff.mp hqB
  obtain ⟨b, hqb⟩ := mem_leftProjection_iff.mp hqC
  have hac : (a, b) ∈ relationCompose B C := ⟨q, haq, hqb⟩
  have hnotc : a ∉ congruencePairs c := by
    intro ha
    exact hqnot ((hB.matching a.1 a.2 q.1 q.2 haq).mp ha)
  have hnote : b ∉ congruencePairs e := by
    intro hb
    exact hqnot ((hC.matching q.1 q.2 b.1 b.2 hqb).mpr hb)
  refine ⟨hB.compatible.compose hC.compatible, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hmem
    obtain ⟨r, hBr, hCr⟩ := hmem
    exact ⟨r, hB.left_stable a₁ a₂ a₁' a₂' r.1 r.2 ha₁ ha₂ hBr, hCr⟩
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hmem
    obtain ⟨r, hBr, hCr⟩ := hmem
    exact ⟨r, hBr, hC.right_stable r.1 r.2 b₁ b₂ b₁' b₂' hb₁ hb₂ hCr⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · rintro ⟨a₁, a₂⟩ ha₂
      obtain ⟨y, hy⟩ := hB.diagonal_subdirect.1 a₁
      obtain ⟨z, hz⟩ := hC.diagonal_subdirect.1 y
      exact mem_leftProjection_iff.mpr ⟨(z, z), (y, y),
        hB.left_stable a₁ a₁ a₁ a₂ y y (c.setoid.refl a₁) ha₂ hy, hz⟩
    · intro heq
      exact hnotc ((Eq.to_iff (congrArg (fun T => a ∈ T) heq)).mpr
        (mem_leftProjection_iff.mpr ⟨b, hac⟩))
  · apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · rintro ⟨b₁, b₂⟩ hb₂
      obtain ⟨y, hy⟩ := hC.diagonal_subdirect.2 b₁
      obtain ⟨z, hz⟩ := hB.diagonal_subdirect.2 y
      exact mem_rightProjection_iff.mpr ⟨(z, z), (y, y), hz,
        hC.right_stable y y b₁ b₁ b₁ b₂ (e.setoid.refl b₁) hb₂ hy⟩
    · intro heq
      exact hnote ((Eq.to_iff (congrArg (fun T => b ∈ T) heq)).mpr
        (mem_rightProjection_iff.mpr ⟨a, hac⟩))
  · intro a₁ a₂ b₁ b₂ hmem
    obtain ⟨r, hBr, hCr⟩ := hmem
    exact (hB.matching a₁ a₂ r.1 r.2 hBr).trans (hC.matching r.1 r.2 b₁ b₂ hCr)

end ImpDichotomy.CSP.Relations

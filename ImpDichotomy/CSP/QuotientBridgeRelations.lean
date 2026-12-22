import ImpDichotomy.CSP.EqualityBridgePrimeCertificate
import ImpDichotomy.Algebra.MaximalCongruences

/-!
# Actual bridge relations on the congruence quotient

The relation on the quotient is defined using representatives.  Stability
proves its exact representative-independent membership rule.  The induced
bridge is compatible with the actual quotient operation, its congruence is
equality, and a full diagonal is retained.  This is the quotient step in
Zhuk Theorem 8.17.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem quotient_out_related (c : OperationCongruence w) (a : D) :
    c.setoid.r (c.quotientHom a).out a := Quotient.exact (Quotient.out_eq (c.quotientHom a))

@[simp]
theorem quotientHom_out (c : OperationCongruence w) (a : Quotient c.setoid) :
    c.quotientHom a.out = a := Quotient.out_eq a

theorem quotient_out_related_iff (c : OperationCongruence w) (a b : Quotient c.setoid) :
    c.setoid.r a.out b.out ↔ a = b := by
  constructor
  · intro h
    have heq := Quotient.sound h
    change c.quotientHom a.out = c.quotientHom b.out at heq
    simpa only [quotientHom_out] using heq
  · intro heq
    subst b
    exact c.setoid.refl a.out

noncomputable def quotientPairRelation (c : OperationCongruence w) (ω : Set (D × D)) :
    Set (Quotient c.setoid × Quotient c.setoid) :=
  {p | (p.1.out, p.2.out) ∈ ω}

theorem quotientPairRelation_mk_iff (c : OperationCongruence w) {ω : Set (D × D)}
    (hstable : StableBinary (congruencePairs c) ω) (a b : D) :
    (c.quotientHom a, c.quotientHom b) ∈ quotientPairRelation c ω ↔ (a, b) ∈ ω := by
  constructor
  · intro h
    exact hstable.2 a (c.quotientHom b).out b (quotient_out_related c b)
      (hstable.1 (c.quotientHom a).out (c.quotientHom b).out a (quotient_out_related c a) h)
  · intro h
    exact hstable.2 (c.quotientHom a).out b (c.quotientHom b).out (c.setoid.symm (quotient_out_related c b))
      (hstable.1 a b (c.quotientHom a).out (c.setoid.symm (quotient_out_related c a)) h)

noncomputable def quotientBridge (c : OperationCongruence w) (B : Set ((D × D) × (D × D))) :
    Set (((Quotient c.setoid) × Quotient c.setoid) × ((Quotient c.setoid) × Quotient c.setoid)) :=
  {p | ((p.1.1.out, p.1.2.out), (p.2.1.out, p.2.2.out)) ∈ B}

theorem quotientBridge_mk_iff {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (a₁ a₂ b₁ b₂ : D) :
    ((c.quotientHom a₁, c.quotientHom a₂), (c.quotientHom b₁, c.quotientHom b₂)) ∈
      quotientBridge c B ↔ ((a₁, a₂), (b₁, b₂)) ∈ B := by
  constructor
  · intro h
    exact hB.right_stable a₁ a₂ (c.quotientHom b₁).out (c.quotientHom b₂).out b₁ b₂
      (quotient_out_related c b₁) (quotient_out_related c b₂)
      (hB.left_stable (c.quotientHom a₁).out (c.quotientHom a₂).out a₁ a₂
        (c.quotientHom b₁).out (c.quotientHom b₂).out
        (quotient_out_related c a₁) (quotient_out_related c a₂) h)
  · intro h
    exact hB.right_stable (c.quotientHom a₁).out (c.quotientHom a₂).out b₁ b₂
      (c.quotientHom b₁).out (c.quotientHom b₂).out
      (c.setoid.symm (quotient_out_related c b₁)) (c.setoid.symm (quotient_out_related c b₂))
      (hB.left_stable a₁ a₂ (c.quotientHom a₁).out (c.quotientHom a₂).out b₁ b₂
        (c.setoid.symm (quotient_out_related c a₁)) (c.setoid.symm (quotient_out_related c a₂)) h)

theorem quotientBridge_leftProjection {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B) :
    Prod.fst '' quotientBridge c B = quotientPairRelation c (Prod.fst '' B) := by
  ext p
  rw [mem_leftProjection_iff]
  constructor
  · rintro ⟨q, hq⟩
    exact mem_leftProjection_iff.mpr ⟨(q.1.out, q.2.out), hq⟩
  · intro hp
    obtain ⟨q, hq⟩ := mem_leftProjection_iff.mp hp
    refine ⟨(c.quotientHom q.1, c.quotientHom q.2), ?_⟩
    have hmem := (quotientBridge_mk_iff hB p.1.out p.2.out q.1 q.2).mpr hq
    simpa only [quotientHom_out] using hmem

theorem quotientBridge_rightProjection {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B) :
    Prod.snd '' quotientBridge c B = quotientPairRelation c (Prod.snd '' B) := by
  ext p
  rw [mem_rightProjection_iff]
  constructor
  · rintro ⟨q, hq⟩
    exact mem_rightProjection_iff.mpr ⟨(q.1.out, q.2.out), hq⟩
  · intro hp
    obtain ⟨q, hq⟩ := mem_rightProjection_iff.mp hp
    refine ⟨(c.quotientHom q.1, c.quotientHom q.2), ?_⟩
    have hmem := (quotientBridge_mk_iff hB q.1 q.2 p.1.out p.2.out).mpr hq
    simpa only [quotientHom_out] using hmem

theorem quotientPairRelation_strict {c : OperationCongruence w} {ω : Set (D × D)}
    (hstable : StableBinary (congruencePairs c) ω) (hstrict : congruencePairs c ⊂ ω) :
    congruencePairs (OperationCongruence.equality (w := c.quotientOperation)) ⊂ quotientPairRelation c ω := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    change a = b at hab
    subst b
    exact hstrict.le (c.setoid.refl a.out)
  · intro heq
    obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hstrict
    have hqmem := (quotientPairRelation_mk_iff c hstable p.1 p.2).mpr hp
    have hqeq : c.quotientHom p.1 = c.quotientHom p.2 :=
      (Eq.to_iff (congrArg (fun R => (c.quotientHom p.1, c.quotientHom p.2) ∈ R) heq)).mpr hqmem
    exact hpnot (Quotient.exact hqeq)

theorem IsBridge.quotient {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) :
    IsBridge (OperationCongruence.equality (w := c.quotientOperation))
      (OperationCongruence.equality (w := c.quotientOperation)) (quotientBridge c B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hmem := hB.compatible (fun r => ((a r).1.out, (a r).2.out))
      (fun r => ((b r).1.out, (b r).2.out)) hab
    exact (quotientBridge_mk_iff hB _ _ _ _).mpr hmem
  · intro a₁ a₂ a₁' a₂' b₁ b₂ ha₁ ha₂ hab
    change a₁ = a₁' at ha₁
    change a₂ = a₂' at ha₂
    subst a₁'
    subst a₂'
    exact hab
  · intro a₁ a₂ b₁ b₂ b₁' b₂' hb₁ hb₂ hab
    change b₁ = b₁' at hb₁
    change b₂ = b₂' at hb₂
    subst b₁'
    subst b₂'
    exact hab
  · rw [quotientBridge_leftProjection hB]
    exact quotientPairRelation_strict hB.leftProjection_stable hB.left_projection
  · rw [quotientBridge_rightProjection hB]
    exact quotientPairRelation_strict hB.rightProjection_stable hB.right_projection
  · intro a₁ a₂ b₁ b₂ hab
    have hiff := hB.matching a₁.out a₂.out b₁.out b₂.out hab
    simpa only [quotient_out_related_iff] using hiff

theorem quotientBridge_diagonal_full {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hfull : bridgeDiagonal B = Set.univ) :
    bridgeDiagonal (quotientBridge c B) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  exact (Eq.to_iff (congrArg (fun R => (p.1.out, p.2.out) ∈ R) hfull)).mpr (Set.mem_univ _)

end ImpDichotomy.CSP.Relations

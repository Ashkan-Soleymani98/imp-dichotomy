import ImpDichotomy.CSP.QuotientBridgeRelations

/-!
# Minimal stable extensions descend to the actual quotient

Competing quotient relations are pulled back along the quotient map.
Compatibility, stability, strictness, and inclusion are proved for that
actual pullback.  Original minimality then proves quotient minimality;
no quotient classifier or minimality interface is assumed.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

noncomputable def quotientPullbackPair (c : OperationCongruence w)
    (δ : Set (Quotient c.setoid × Quotient c.setoid)) : Set (D × D) :=
  {p | (c.quotientHom p.1, c.quotientHom p.2) ∈ δ}

theorem quotientPullbackPair_compatible (c : OperationCongruence w)
    {δ : Set (Quotient c.setoid × Quotient c.setoid)}
    (hδ : CompatibleRelation c.quotientOperation c.quotientOperation δ) :
    CompatibleRelation w w (quotientPullbackPair c δ) := by
  intro a b hab
  have hmem := hδ (fun r => c.quotientHom (a r)) (fun r => c.quotientHom (b r)) hab
  simpa only [quotientPullbackPair, Set.mem_setOf_eq, c.quotientHom.map_operation] using hmem

theorem quotientPullbackPair_stable (c : OperationCongruence w)
    (δ : Set (Quotient c.setoid × Quotient c.setoid)) :
    StableBinary (congruencePairs c) (quotientPullbackPair c δ) := by
  constructor
  · intro a b a' haa' hab
    have heq : c.quotientHom a = c.quotientHom a' := Quotient.sound haa'
    change (c.quotientHom a', c.quotientHom b) ∈ δ
    rw [← heq]
    exact hab
  · intro a b b' hbb' hab
    have heq : c.quotientHom b = c.quotientHom b' := Quotient.sound hbb'
    change (c.quotientHom a, c.quotientHom b') ∈ δ
    rw [← heq]
    exact hab

theorem quotientPairRelation_pullback (c : OperationCongruence w)
    (δ : Set (Quotient c.setoid × Quotient c.setoid)) :
    quotientPairRelation c (quotientPullbackPair c δ) = δ := by
  ext p
  simp only [quotientPairRelation, quotientPullbackPair, Set.mem_setOf_eq, quotientHom_out]

theorem quotientPullbackPair_strict (c : OperationCongruence w)
    {δ : Set (Quotient c.setoid × Quotient c.setoid)}
    (hstrict : congruencePairs (OperationCongruence.equality (w := c.quotientOperation)) ⊂ δ) :
    congruencePairs c ⊂ quotientPullbackPair c δ := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    exact hstrict.le (Quotient.sound hab)
  · intro heq
    obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hstrict
    have hmem : (p.1.out, p.2.out) ∈ quotientPullbackPair c δ := by
      simpa only [quotientPullbackPair, Set.mem_setOf_eq, quotientHom_out] using hp
    have hrel : c.setoid.r p.1.out p.2.out :=
      (Eq.to_iff (congrArg (fun R => (p.1.out, p.2.out) ∈ R) heq)).mpr hmem
    exact hpnot ((quotient_out_related_iff c p.1 p.2).mp hrel)

theorem IsMinimalStableExtension.quotient {c : OperationCongruence w} {ω : Set (D × D)}
    (hω : IsMinimalStableExtension c ω) :
    IsMinimalStableExtension (OperationCongruence.equality (w := c.quotientOperation))
      (quotientPairRelation c ω) := by
  refine ⟨?_, ?_, quotientPairRelation_strict hω.stable hω.strict, ?_⟩
  · intro a b hab
    have hmem := hω.compatible (fun r => (a r).out) (fun r => (b r).out) hab
    exact (quotientPairRelation_mk_iff c hω.stable _ _).mpr hmem
  · constructor
    · intro a b a' haa' hab
      change a = a' at haa'
      exact haa' ▸ hab
    · intro a b b' hbb' hab
      change b = b' at hbb'
      exact hbb' ▸ hab
  · intro δ hδ _hstable hstrict hsub
    have hle : quotientPullbackPair c δ ⊆ ω := by
      rintro ⟨a, b⟩ hab
      exact (quotientPairRelation_mk_iff c hω.stable a b).mp (hsub hab)
    have heq := hω.minimal _ (quotientPullbackPair_compatible c hδ) (quotientPullbackPair_stable c δ)
      (quotientPullbackPair_strict c hstrict) hle
    have hqeq := congrArg (quotientPairRelation c) heq
    rw [quotientPairRelation_pullback] at hqeq
    exact hqeq

theorem quotientBridge_minimal {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hminimal : IsMinimalStableExtension c (Prod.fst '' B)) :
    IsMinimalStableExtension (OperationCongruence.equality (w := c.quotientOperation))
      (Prod.fst '' quotientBridge c B) := by
  rw [quotientBridge_leftProjection hB]
  exact hminimal.quotient

end ImpDichotomy.CSP.Relations

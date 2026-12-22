import ImpDichotomy.CSP.IrreducibleCongruenceCovers

/-!
# Minimal compatible stable binary extensions

Finite minimization constructs a minimal extension inside any given strict
compatible stable extension of a congruence.  The extension need not be an
equivalence relation, and minimality is not strengthened to a least-cover
property.  This is the local relation choice in Zhuk Theorem 8.17.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

structure IsMinimalStableExtension (c : OperationCongruence w) (ω : Set (D × D)) : Prop where
  compatible : CompatibleRelation w w ω
  stable : StableBinary (congruencePairs c) ω
  strict : congruencePairs c ⊂ ω
  minimal : ∀ δ : Set (D × D), CompatibleRelation w w δ →
    StableBinary (congruencePairs c) δ → congruencePairs c ⊂ δ → δ ⊆ ω → δ = ω

theorem exists_minimal_stable_extension_below [Finite D]
    (c : OperationCongruence w) (ω : Set (D × D))
    (hω : CompatibleRelation w w ω) (hstable : StableBinary (congruencePairs c) ω)
    (hstrict : congruencePairs c ⊂ ω) :
    ∃ δ : Set (D × D), δ ⊆ ω ∧ IsMinimalStableExtension c δ := by
  classical
  let candidates : Set (Set (D × D)) := {δ | δ ⊆ ω ∧ CompatibleRelation w w δ ∧
    StableBinary (congruencePairs c) δ ∧ congruencePairs c ⊂ δ}
  obtain ⟨δ, hδ, hmin⟩ := Set.exists_min_image candidates Set.ncard
    (Set.toFinite _) ⟨ω, Set.Subset.rfl, hω, hstable, hstrict⟩
  refine ⟨δ, hδ.1, hδ.2.1, hδ.2.2.1, hδ.2.2.2, ?_⟩
  intro ε hε hεstable hεstrict hεδ
  have hcard : δ.ncard ≤ ε.ncard := hmin ε ⟨hεδ.trans hδ.1, hε, hεstable, hεstrict⟩
  exact Set.eq_of_subset_of_ncard_le hεδ hcard

end ImpDichotomy.CSP.Relations

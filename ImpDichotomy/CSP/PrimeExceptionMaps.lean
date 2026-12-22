import ImpDichotomy.CSP.TrimmedBridges

/-!
# A pointed map cannot collapse a prime-certified off-diagonal pair

This is the prime-certificate step in Zhuk Lemma 8.18.  Applying the basic
operation to constant diagonal tuples and one certified tuple leaves its
prime value unchanged.  Consequently the actual unary pointed map
reflects the congruence test on the certified pair projection.  No
injectivity, surjectivity, or pointed-map behavior is assumed.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra
open scoped BigOperators

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem PrimePairCertificate.pointed_preserves_value
    {c : OperationCongruence w} {ω : Set (D × D)} (C : PrimePairCertificate c ω)
    (hω : congruencePairs c ⊆ ω) (i : Fin k) (base a b : D) (z : ZMod C.prime)
    (hz : ((a, b), z) ∈ C.relation) :
    ((pointed w i base a, pointed w i base b), z) ∈ C.relation := by
  have hbase : ((base, base), 0) ∈ C.relation :=
    (C.zero_section base base).mpr ⟨hω (c.setoid.refl base), c.setoid.refl base⟩
  have hinputs (j : Fin k) :
      ((oneException base a i j, oneException base b i j),
        oneException (0 : ZMod C.prime) z i j) ∈ C.relation := by
    by_cases hji : j = i
    · simpa only [oneException, if_pos hji] using hz
    · simpa only [oneException, if_neg hji] using hbase
  have h := C.compatible
    (fun j => (oneException base a i j, oneException base b i j))
    (oneException (0 : ZMod C.prime) z i) hinputs
  change ((pointed w i base a, pointed w i base b),
    ∑ j, oneException (0 : ZMod C.prime) z i j) ∈ C.relation at h
  rw [sum_oneException_of_sum_constant i 0 z (by simp)] at h
  exact h

/-- The pointed map preserves the certificate's projection and reflects
congruence exactly on that projection. -/
theorem PrimePairCertificate.pointed_reflects_congruence
    {c : OperationCongruence w} {ω : Set (D × D)} (C : PrimePairCertificate c ω)
    (hω : congruencePairs c ⊆ ω) (i : Fin k) (base : D)
    {a b : D} (hab : (a, b) ∈ ω) :
    (pointed w i base a, pointed w i base b) ∈ ω ∧
      (c.setoid.r (pointed w i base a) (pointed w i base b) ↔ c.setoid.r a b) := by
  have hproj := hab
  rw [← C.projection] at hproj
  obtain ⟨z, hz⟩ := mem_leftProjection_iff.mp hproj
  have hpoint := C.pointed_preserves_value hω i base a b z hz
  refine ⟨?_, (C.zero_test _ _ z hpoint).trans (C.zero_test a b z hz).symm⟩
  rw [← C.projection]
  exact mem_leftProjection_iff.mpr ⟨z, hpoint⟩

theorem PrimePairCertificate.pointed_not_congruent
    {c : OperationCongruence w} {ω : Set (D × D)} (C : PrimePairCertificate c ω)
    (hω : congruencePairs c ⊆ ω) (i : Fin k) (base : D)
    {a b : D} (hab : (a, b) ∈ ω) (hnot : ¬c.setoid.r a b) :
    ¬c.setoid.r (pointed w i base a) (pointed w i base b) :=
  fun h => hnot ((C.pointed_reflects_congruence hω i base hab).2.mp h)

/-- The certificate premise is discharged by the actual full-bridge theorem. -/
theorem IsIrreducibleCongruence.exists_cover_pointed_reflection [Finite D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k) {c : OperationCongruence w}
    (hc : IsIrreducibleCongruence c) {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) :
    ∃ ω : Set (D × D), CompatibleRelation w w ω ∧ StableBinary (congruencePairs c) ω ∧
      congruencePairs c ⊂ ω ∧
      (∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs c) δ →
        congruencePairs c ⊂ δ → ω ⊆ δ) ∧
      ∀ i : Fin k, ∀ base a b : D, (a, b) ∈ ω →
        (pointed w i base a, pointed w i base b) ∈ ω ∧
          (c.setoid.r (pointed w i base a) (pointed w i base b) ↔ c.setoid.r a b) := by
  obtain ⟨ω, hω, hstable, hstrict, hleast, ⟨C⟩⟩ :=
    hc.exists_primePairCertificate hw hk hB hfull
  exact ⟨ω, hω, hstable, hstrict, hleast,
    fun i base _a _b hab => C.pointed_reflects_congruence hstrict.le i base hab⟩

end ImpDichotomy.CSP.Relations

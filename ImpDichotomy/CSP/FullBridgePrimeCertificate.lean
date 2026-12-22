import ImpDichotomy.CSP.QuotientMinimalExtensions

/-!
# A prime coordinate from a full-diagonal bridge

Zhuk Theorem 8.17.  The equality case is proved by actual strong carrier
induction; the actual congruence quotient reduces the general case to it.
The certificate is pulled back along the proved quotient homomorphism.
No rich-relation classifier, Boolean-clone theorem, bridge theorem, or
recursive certificate interface is an unproved premise of the endpoint.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem pullback_primePairCertificate_from_quotient
    {c : OperationCongruence w} {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B)
    (C : PrimePairCertificate (OperationCongruence.equality (w := c.quotientOperation))
      (Prod.fst '' quotientBridge c B)) : Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  let ζ : Set ((D × D) × ZMod C.prime) :=
    {r | ((c.quotientHom r.1.1, c.quotientHom r.1.2), r.2) ∈ C.relation}
  refine ⟨⟨C.prime, C.isPrime, ζ, ?_, C.idempotent, ?_, ?_⟩⟩
  · intro a b hab
    have hmem := C.compatible (fun r => (c.quotientHom (a r).1, c.quotientHom (a r).2)) b hab
    simpa only [ζ, Set.mem_setOf_eq, Algebra.productOperation, c.quotientHom.map_operation] using hmem
  · ext p
    rw [mem_leftProjection_iff]
    change (∃ z, ((c.quotientHom p.1, c.quotientHom p.2), z) ∈ C.relation) ↔ p ∈ Prod.fst '' B
    rw [← mem_leftProjection_iff, C.projection, quotientBridge_leftProjection hB]
    exact quotientPairRelation_mk_iff c hB.leftProjection_stable p.1 p.2
  · intro a b z hz
    have hzero := C.zero_test (c.quotientHom a) (c.quotientHom b) z hz
    change (c.quotientHom a = c.quotientHom b ↔ z = 0) at hzero
    exact (show c.setoid.r a b ↔ c.quotientHom a = c.quotientHom b from
      ⟨Quotient.sound, Quotient.exact⟩).trans hzero

/-- Theorem 8.17, retaining the actual compatible relation and exact
projection/zero test in the certificate.  The sole extension assumption is
the source's mathematical minimality of the original pair projection. -/
theorem primePairCertificate_of_full_bridge [Finite D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ)
    (hminimal : IsMinimalStableExtension c (Prod.fst '' B)) :
    Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  classical
  obtain ⟨p, _, hpnot⟩ := Set.exists_of_ssubset hB.left_projection
  have hne : c.quotientHom p.1 ≠ c.quotientHom p.2 := fun h => hpnot (Quotient.exact h)
  letI : Nontrivial (Quotient c.setoid) := ⟨⟨c.quotientHom p.1, c.quotientHom p.2, hne⟩⟩
  have hspecial := c.quotientHom.specialWnu_of_surjective c.quotientHom_surjective hw
  have hQ := hB.quotient
  have hQfull := quotientBridge_diagonal_full (c := c) hfull
  have hQminimal := quotientBridge_minimal hB hminimal
  obtain ⟨C⟩ := primePairCertificate_of_equality_full_bridge hspecial hk (fun _ _ => Iff.rfl)
    hQ hQfull hQminimal
  exact pullback_primePairCertificate_from_quotient hB C

end ImpDichotomy.CSP.Relations

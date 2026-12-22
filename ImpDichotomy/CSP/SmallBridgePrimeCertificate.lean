import ImpDichotomy.CSP.SmallSubuniverseBridgeAlgebras
import ImpDichotomy.CSP.FullBridgePolynomialObstruction
import ImpDichotomy.CSP.SimpleWNUClassification

/-!
# A prime certificate in the minimal-carrier full-bridge case

This closes the concrete local base case of Zhuk Theorem 8.17: every
proper subuniverse is subsingleton.  Bridge normalization and actual term
arguments derive simplicity and absence of proper binary absorbers,
centers, and polynomial completeness.  The proved simple special-WNU
classification then supplies an actual abelian sum group.  Its prime
isomorphism gives the required compatible third coordinate.

The general quotient and proper-subuniverse induction of Theorem 8.17 is
not assumed or claimed here.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions
open scoped BigOperators

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

structure PrimePairCertificate (c : OperationCongruence w) (ω : Set (D × D)) where
  prime : ℕ
  isPrime : prime.Prime
  relation : Set ((D × D) × ZMod prime)
  compatible : CompatibleRelation (Algebra.productOperation w w)
    (sumOperation (G := ZMod prime) (k := k)) relation
  idempotent : IsIdempotent (sumOperation (G := ZMod prime) (k := k))
  projection : Prod.fst '' relation = ω
  zero_test : ∀ a b : D, ∀ z : ZMod prime, ((a, b), z) ∈ relation →
    (c.setoid.r a b ↔ z = 0)

theorem PrimePairCertificate.zero_section {c : OperationCongruence w} {ω : Set (D × D)}
    (C : PrimePairCertificate c ω) (a b : D) :
    ((a, b), 0) ∈ C.relation ↔ (a, b) ∈ ω ∧ c.setoid.r a b := by
  constructor
  · intro h
    refine ⟨?_, (C.zero_test a b 0 h).mpr rfl⟩
    rw [← C.projection]
    exact mem_leftProjection_iff.mpr ⟨0, h⟩
  · rintro ⟨hω, hc⟩
    rw [← C.projection] at hω
    obtain ⟨z, hz⟩ := mem_leftProjection_iff.mp hω
    have hz0 := (C.zero_test a b z hz).mp hc
    exact hz0 ▸ hz

theorem primePairCertificate_of_abelian_sum [Finite D] [AddCommGroup D] [Nontrivial D]
    (hid : IsIdempotent w) (heqw : w = sumOperation (G := D) (k := k))
    (hsimple : IsSimple w) (c : OperationCongruence w)
    (heqc : ∀ a b : D, c.setoid.r a b ↔ a = b)
    (ω : Set (D × D)) (hω : CompatibleRelation w w ω) :
    Nonempty (PrimePairCertificate c ω) := by
  have hsumSimple : IsSimple (sumOperation (G := D) (k := k)) := heqw ▸ hsimple
  letI : IsSimpleAddGroup D := isSimpleAddGroup_of_sum_simple hsumSimple
  let p := Nat.card D
  have hp : p.Prime := IsSimpleAddGroup.prime_card
  let e : D ≃+ ZMod p := (zmodAddCyclicAddEquiv (G := D) inferInstance).symm
  let ζ : Set ((D × D) × ZMod p) := {r | r.1 ∈ ω ∧ e r.1.1 - e r.1.2 = r.2}
  refine ⟨⟨p, hp, ζ, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    refine ⟨hω (fun r => (a r).1) (fun r => (a r).2) (fun r => (hab r).1), ?_⟩
    change e (w (fun r => (a r).1)) - e (w (fun r => (a r).2)) = ∑ r, b r
    rw [heqw]
    change e (∑ r, (a r).1) - e (∑ r, (a r).2) = ∑ r, b r
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun r _ => (hab r).2)
  · intro z
    have h := congrArg e (hid (e.symm z))
    rw [heqw] at h
    simpa only [sumOperation, map_sum, e.apply_symm_apply] using h
  · ext q
    rw [mem_leftProjection_iff]
    simp [ζ]
  · intro a b z hz
    rw [heqc]
    have h : e a - e b = z := hz.2
    constructor
    · intro hab
      rw [hab, sub_self] at h
      exact h.symm
    · intro hz0
      exact e.injective (sub_eq_zero.mp (h.trans hz0))

/-- The actual prime witness for the source's no-proper-subuniverse-of-size
at-least-two case.  Minimality of the pair projection is not needed in
this case, and no rich-relation/group representation is a premise. -/
theorem primePairCertificate_of_small_full_bridge [Fintype D] [Nontrivial D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsmall : SmallProperSubuniverses w) {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B)
    (hfull : bridgeDiagonal B = Set.univ) :
    Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  have hN := hB.symmetrization
  have hNfull := bridgeSymmetrization_diagonal_full hfull
  have hNpair := bridgeSymmetrization_pairReflexive B
  have hsimple := hsmall.isSimple hw.1.1
  have hno := hsmall.noProperBinaryAbsorber hw.1.1 hN hNfull hNpair
  have hnocenter := hsmall.noProperCenter hw.1.1 hk hN hNfull hNpair
  have hnotpc := not_polynomiallyComplete_of_full_bridge hN hNfull hNpair
  obtain ⟨group, heqw⟩ := simple_special_wnu_abelian_sum_of_no_center hw hk hsimple hno hnocenter hnotpc
  letI := group
  have heqc : ∀ a b : D, c.setoid.r a b ↔ a = b := by
    rcases hsimple c with heq | htop
    · exact heq
    · obtain ⟨p, _, hpnot⟩ := Set.exists_of_ssubset hB.left_projection
      exact False.elim (hpnot (htop p.1 p.2))
  exact primePairCertificate_of_abelian_sum hw.1.1 heqw hsimple c heqc _ hB.leftProjection_compatible

end ImpDichotomy.CSP.Relations

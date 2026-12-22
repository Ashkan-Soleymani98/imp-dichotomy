import ImpDichotomy.CSP.MinimalBridgePointedIdentities
import ImpDichotomy.CSP.BridgeProjectionPointedMaps

/-!
# Exact coordinate forks on the minimum polynomial bridge retract

All pointed identities are derived from minimum image cardinality and
actual class certificates.  The first and third coordinate forks of the
actual retracted relation are therefore exactly the restricted original
congruences, as required in Zhuk Lemma 8.18.  No fork equality or
pointed-map behavior is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k r : ℕ} {w : (Fin k → D) → D} {h : D → D}

theorem retractBridge_rightProjection_eq
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a) :
    Prod.snd '' retractBridge B h = restrictedPairRelation (Set.range h) (Prod.snd '' B) := by
  apply Set.Subset.antisymm (retractBridge_rightProjection_subset B h)
  rintro ⟨b₁, b₂⟩ hp
  obtain ⟨⟨a₁, a₂⟩, hab⟩ := mem_rightProjection_iff.mp hp
  have hm := hpoly.bridge_mem hB href hab
  rw [fixed_of_mem_range hid b₁.property, fixed_of_mem_range hid b₂.property] at hm
  let a₁' : Set.range h := ⟨h a₁, ⟨a₁, rfl⟩⟩
  let a₂' : Set.range h := ⟨h a₂, ⟨a₂, rfl⟩⟩
  exact mem_rightProjection_iff.mpr ⟨(a₁', a₂'), hm⟩

theorem minimum_retract_coordinateForks [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : bridgeDiagonal B = congruencePairs d)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hdifference : CarriesDifference (congruencePairs d) (Prod.snd '' B) h)
    (hmin : ∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) →
      CarriesDifference (congruencePairs d) (Prod.snd '' B) g →
        (Set.range h).ncard ≤ (Set.range g).ncard)
    (term : AlgebraTerm k (Fin r)) (hr : 2 ≤ r)
    (ht : IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h))) :
    coordinateFork (bridgeTupleRelation (retractBridge B h)) (0 : Fin 4) =
      restrictedPairRelation (Set.range h) (congruencePairs c) ∧
    coordinateFork (bridgeTupleRelation (retractBridge B h)) (2 : Fin 4) =
      restrictedPairRelation (Set.range h) (congruencePairs d) := by
  have hret := hB.retract href hpoly hid hdifference
  have hterm := hret.term term
  have hleftRet : Prod.fst '' retractBridge B h ⊆
      congruencePairs (termCongruence (polynomialRetractCongruence hpoly d) term) := by
    intro p hp
    obtain ⟨q, hpq⟩ := mem_leftProjection_iff.mp hp
    exact hleft (show (p.1.val, p.2.val) ∈ Prod.fst '' B from
      mem_leftProjection_iff.mpr ⟨(q.1.val, q.2.val), hpq⟩)
  have hsymRet : ∀ a b : Set.range h, (a, b) ∈ Prod.snd '' retractBridge B h →
      (b, a) ∈ Prod.snd '' retractBridge B h := by
    intro a b hab
    rw [retractBridge_rightProjection_eq hB href hpoly hid] at hab ⊢
    exact hB.rightProjection_symmetric_of_least hleast a.val b.val hab
  have hpointedRet : ∀ a b : Set.range h, (a, b) ∈ Prod.snd '' retractBridge B h →
      ¬(termCongruence (polynomialRetractCongruence hpoly d) term).setoid.r a b →
      ∀ i : Fin r, ∀ x : Set.range h,
        pointed (term.eval (polynomialRetractOperation w h)) i a x = x := by
    intro a b hab hnot i x
    have hproj := retractBridge_rightProjection_subset B h hab
    exact minimal_bridge_retract_pointed_eq hB href hdiag hcross hleft hleast hpoly hid
      hdifference hmin term hr ht a b hproj hnot i x
  have htuple := hterm.tuplePointedIdentities_of_rightProjection
    (fun _ _ _ _ hp => hcross _ _ _ _ hp) hleftRet hsymRet hpointedRet
  constructor
  · rw [← bridgeFirstFork_eq_coordinateFork]
    exact bridgeFirstFork_eq_of_pointed hr hterm (retractBridge_reflexive href h) htuple
  · rw [← bridgeThirdFork_eq_coordinateFork]
    exact bridgeThirdFork_eq_of_pointed hr hterm (retractBridge_reflexive href h) htuple

end ImpDichotomy.CSP.Relations

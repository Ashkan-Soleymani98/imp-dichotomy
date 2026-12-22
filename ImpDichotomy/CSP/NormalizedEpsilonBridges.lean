import ImpDichotomy.CSP.EpsilonGlobalBridge
import ImpDichotomy.CSP.MinimumRetractForks
import ImpDichotomy.CSP.BinarySpecialTerms

/-!
# The enlarged-diagonal epsilon bridge from a normalized original bridge

Minimum polynomial retracts, their special WNU terms, exact coordinate
forks, epsilon matching on the retract, and matching on the original
domain are all constructed and proved.  No intermediate retract,
pointed-map, fork, or epsilon-correctness premise remains.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem normalized_epsilon_isBridge [Finite D]
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : bridgeDiagonal B = congruencePairs d)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ) :
    IsBridge d d (epsilonRelation B) ∧ BridgeReflexive (epsilonRelation B) ∧
      ∃ a b : D, ¬d.setoid.r a b ∧ (a, b) ∈ bridgeDiagonal (epsilonRelation B) := by
  classical
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.right_projection
  obtain ⟨h, hpoly, hid, hdiff, hmin⟩ := exists_minimal_polynomial_retract w
    (congruencePairs d) (Prod.snd '' B) ⟨p, hp, hpnot⟩
  letI : Fintype (Set.range h) := Fintype.ofFinite _
  obtain ⟨r, hr, term, ht⟩ := weakNearUnanimity_exists_special_term_two hk
    (polynomialRetractOperation_wnu hid hw)
  have hret := hB.retract href hpoly hid hdiff
  have hterm := hret.term term
  have hforks := minimum_retract_coordinateForks hB href hdiag hcross hleft hleast
    hpoly hid hdiff hmin term (by omega) ht
  have hfirst : bridgeFirstFork (retractBridge B h) =
      congruencePairs (termCongruence (polynomialRetractCongruence hpoly c) term) := by
    rw [bridgeFirstFork_eq_coordinateFork]
    exact hforks.1
  have hthird : bridgeThirdFork (retractBridge B h) =
      congruencePairs (termCongruence (polynomialRetractCongruence hpoly d) term) := by
    rw [bridgeThirdFork_eq_coordinateFork]
    exact hforks.2
  have hleftRet : Prod.fst '' retractBridge B h ⊆
      congruencePairs (termCongruence (polynomialRetractCongruence hpoly d) term) := by
    intro p hp
    obtain ⟨q, hpq⟩ := mem_leftProjection_iff.mp hp
    exact hleft (show (p.1.val, p.2.val) ∈ Prod.fst '' B from
      mem_leftProjection_iff.mpr ⟨(q.1.val, q.2.val), hpq⟩)
  have hmatchingRet := epsilonRelation_matching hterm
    (fun _ _ _ _ hp => hcross _ _ _ _ hp) hleftRet hfirst hthird
  exact ⟨epsilonRelation_isBridge_of_retract hB href hcross hleft hleast hpoly hid hdiff hmatchingRet,
    epsilonRelation_reflexive href, (epsilonRelation_witnesses hB href hcross hleft).2⟩

end ImpDichotomy.CSP.Relations

import ImpDichotomy.CSP.RestrictedMinimalBridges
import ImpDichotomy.CSP.BridgeMinimalCarrierReduction

/-!
# The full bridge-to-prime theorem for the equality congruence

This discharges the actual smaller-subuniverse induction in Zhuk Theorem
8.17 after its quotient step.  Every recursive input is the proved
restriction of the original bridge to a strictly smaller carrier, with a
concretely minimized stable pair relation.  The local no-smaller-carrier
case uses the already proved simple special-WNU classification.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

theorem equalityBridgePrime_by_card (n : ℕ) :
    ∀ (D : Type) [Fintype D] [Nontrivial D], Fintype.card D = n →
      ∀ (k : ℕ) (w : (Fin k → D) → D) (c : OperationCongruence w),
        (∀ a b : D, c.setoid.r a b ↔ a = b) → IsSpecialWeakNearUnanimity w → 2 ≤ k →
        ∀ B : Set ((D × D) × (D × D)), IsBridge c c B → bridgeDiagonal B = Set.univ →
          PairReflexive B → IsMinimalStableExtension c (Prod.fst '' B) →
          Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ hcard k w c heqc hw hk B hB hfull hpair hminimal
    by_cases hno : NoProperOffDiagonalSubuniverse w (Prod.fst '' B)
    · exact primePairCertificate_of_no_proper_offDiagonal hw hk hB hfull hno
    · unfold NoProperOffDiagonalSubuniverse at hno
      push_neg at hno
      obtain ⟨A, hA, hproper, a, ha, b, hb, hab, hne⟩ := hno
      letI : Fintype A := Fintype.ofFinite _
      letI : Nontrivial A := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hne (congrArg Subtype.val h)⟩⟩
      let cA := restrictedCongruence c hA
      have hcA (u v : A) : cA.setoid.r u v ↔ u = v := by
        change c.setoid.r u.val v.val ↔ u = v
        rw [heqc]
        exact ⟨Subtype.ext, congrArg Subtype.val⟩
      let ambient := restrictedPairRelation A (Prod.fst '' B)
      have hclosed : CompatibleRelation (restrictedOperation hA) (restrictedOperation hA) ambient :=
        restrictedPairRelation_compatible hA hB.leftProjection_compatible
      have hstable : StableBinary (congruencePairs cA) ambient :=
        restrictedPairRelation_stable hA c hminimal.stable
      have hstrict : congruencePairs cA ⊂ ambient := by
        apply Set.ssubset_iff_subset_ne.mpr
        refine ⟨fun p hp => hminimal.strict.le hp, ?_⟩
        intro heq
        have hp : ((⟨a, ha⟩ : A), (⟨b, hb⟩ : A)) ∈ congruencePairs cA :=
          (Eq.to_iff (congrArg (fun R => ((⟨a, ha⟩ : A), (⟨b, hb⟩ : A)) ∈ R) heq)).mpr hab
        exact hne ((heqc a b).mp hp)
      obtain ⟨ω, hin, hω⟩ := exists_minimal_stable_extension_below cA ambient hclosed hstable hstrict
      let BA := restrictedBridge A B ω
      have hBA : IsBridge cA cA BA := restrictedBridge_isBridge hA hB hpair hω hin
      have hBAfull : bridgeDiagonal BA = Set.univ := restrictedBridge_diagonal_full hA hfull hω
      have hBApair : PairReflexive BA := restrictedBridge_pairReflexive hpair hin
      have hBAprojection : Prod.fst '' BA = ω := restrictedBridge_leftProjection hpair hin
      have hBAminimal : IsMinimalStableExtension cA (Prod.fst '' BA) := by
        rw [hBAprojection]
        exact hω
      obtain ⟨z, _, hz⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hproper)
      have hlt : Fintype.card A < n := (Fintype.card_subtype_lt hz).trans_eq hcard
      obtain ⟨C⟩ := ih (Fintype.card A) hlt A rfl k (restrictedOperation hA) cA hcA
        (restrictedOperation_isSpecialWeakNearUnanimity hA hw) hk BA hBA hBAfull hBApair hBAminimal
      have C' : PrimePairCertificate cA ω := by
        rw [← hBAprojection]
        exact C
      exact lift_primePairCertificate_through_bridge hB hfull hpair hminimal
        (restrictedInclusionHom hA) (fun _ _ => Iff.rfl) hω.strict (fun p hp => hin hp) C'

/-- Theorem 8.17 for equality, with the actual strong induction discharged.
The remaining general-congruence passage is an explicit quotient problem. -/
theorem primePairCertificate_of_equality_full_bridge
    {D : Type} [Finite D] [Nontrivial D] {k : ℕ} {w : (Fin k → D) → D}
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k) {c : OperationCongruence w}
    (heqc : ∀ a b : D, c.setoid.r a b ↔ a = b)
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B)
    (hfull : bridgeDiagonal B = Set.univ) (hminimal : IsMinimalStableExtension c (Prod.fst '' B)) :
    Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  classical
  letI : Fintype D := Fintype.ofFinite _
  have hN := hB.symmetrization
  have hNfull := bridgeSymmetrization_diagonal_full hfull
  have hNpair := bridgeSymmetrization_pairReflexive B
  have hNminimal : IsMinimalStableExtension c (Prod.fst '' bridgeSymmetrization B) := by
    rw [bridgeSymmetrization_leftProjection]
    exact hminimal
  obtain ⟨C⟩ := equalityBridgePrime_by_card (Fintype.card D) D rfl k w c heqc hw hk
    (bridgeSymmetrization B) hN hNfull hNpair hNminimal
  rw [bridgeSymmetrization_leftProjection] at C
  exact ⟨C⟩

end ImpDichotomy.CSP.Relations

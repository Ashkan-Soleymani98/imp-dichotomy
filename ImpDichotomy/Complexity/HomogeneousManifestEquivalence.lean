import ImpDichotomy.Complexity.HomogeneousManifestForwardReduction

/-! # Exact polynomial and binary round-trip through the restricted manifest -/

namespace ImpDichotomy.Complexity.HomogeneousManifestEquivalence

variable {D : Type} [Fintype D]

theorem roundTrip_encode (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    HomogeneousInverseReduction.map Γ d
      (HomogeneousManifestForwardReduction.map Γ d ((BinaryInput.inputCodec Γ d).encode q))=
        (BinaryInput.inputCodec Γ d).encode (HomogeneousManifestForwardCorrectness.decoded q) := by
  rw [HomogeneousManifestForwardReduction.map_encode]
  rw [HomogeneousInverseReduction.map_of_decoded Γ d
    (HomogeneousManifestForwardMachine.binary (BinaryInput.Unbounded.eraseInput q))
    (HomogeneousManifestForwardMachine.write (BinaryInput.Unbounded.eraseInput q))
    (HomogeneousManifestForwardMachine.decode_binary _) (HomogeneousManifestForwardMachine.valid_eraseInput Γ d q)]
  exact HomogeneousManifestForwardCorrectness.expansion_binary q

theorem roundTrip_polynomial (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    (HomogeneousManifestForwardCorrectness.decoded q).polynomial.toMvPolynomial=q.polynomial.toMvPolynomial :=
  HomogeneousManifestForwardCorrectness.decoded_polynomial q

theorem roundTrip_nonmembership (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) (bits : Bits) :
    bits∈BinaryInput.nonmembershipLanguage Γ d label ↔
      HomogeneousInverseReduction.map Γ d (HomogeneousManifestForwardReduction.map Γ d bits)∈
        BinaryInput.nonmembershipLanguage Γ d label :=
  (HomogeneousManifestForwardReduction.correct Γ d label hinj bits).trans
    (HomogeneousInverseReduction.correct Γ d label hinj _)

theorem roundTrip_membership (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hinj : Function.Injective label) (bits : Bits) :
    bits∈BinaryInput.membershipLanguage Γ d label ↔
      HomogeneousInverseReduction.map Γ d (HomogeneousManifestForwardReduction.map Γ d bits)∈
        BinaryInput.membershipLanguage Γ d label :=
  not_congr (roundTrip_nonmembership Γ d label hinj bits)

end ImpDichotomy.Complexity.HomogeneousManifestEquivalence

import ImpDichotomy.Complexity.MachineBinaryVerifier
import ImpDichotomy.FiniteGridIdeal

/-! # Binary-time coNP membership for the paper's generated ideal -/

namespace ImpDichotomy.Complexity

namespace BinaryInput

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The complement of the paper's generated-ideal membership problem on the
same binary format. Invalid encodings are excluded from this language. -/
def generatedNonmembershipLanguage (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    DecisionLanguage :=
  {bits | ∃ q : Input Γ d, (inputCodec Γ d).decode bits = some q ∧
    q.polynomial.toMvPolynomial ∉ q.instance.generatedIdeal label}

/-- A total language; as in `membershipLanguage`, invalid encodings are accepted. -/
def generatedMembershipLanguage (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    DecisionLanguage := (generatedNonmembershipLanguage Γ d label)ᶜ

theorem generatedNonmembershipLanguage_eq [Nonempty D] (Γ : Language D) (d : ℕ)
    (label : D → ℚ) (hl : Function.Injective label) :
    generatedNonmembershipLanguage Γ d label = nonmembershipLanguage Γ d label := by
  ext bits
  simp only [generatedNonmembershipLanguage, nonmembershipLanguage, Set.mem_setOf_eq,
    generatedIdeal_eq_vanishingIdeal _ label hl]

theorem generatedMembershipLanguage_eq [Nonempty D] (Γ : Language D) (d : ℕ)
    (label : D → ℚ) (hl : Function.Injective label) :
    generatedMembershipLanguage Γ d label = membershipLanguage Γ d label := by
  rw [generatedMembershipLanguage, membershipLanguage, generatedNonmembershipLanguage_eq Γ d label hl]

theorem encode_mem_generatedMembershipLanguage (Γ : Language D) (d : ℕ)
    (label : D → ℚ) (q : Input Γ d) :
    (inputCodec Γ d).encode q ∈ generatedMembershipLanguage Γ d label ↔
      q.polynomial.toMvPolynomial ∈ q.instance.generatedIdeal label := by
  classical
  simp [generatedMembershipLanguage, generatedNonmembershipLanguage]

end BinaryInput

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}

theorem generatedNonmembershipLanguage_inNP (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hl : Function.Injective label) :
    InNP (BinaryInput.generatedNonmembershipLanguage Γ d label) := by
  rw [BinaryInput.generatedNonmembershipLanguage_eq Γ d label hl]
  exact nonmembershipLanguage_inNP Γ d enumeration label

/-- Unconditional coNP upper bound for the original Lagrange-generated ideal,
with actual binary-time verification and a linear certificate-size bound. -/
theorem generatedMembershipLanguage_inCoNP (Γ : Language D) (d : ℕ)
    (enumeration : D ≃ Fin k) (label : D → ℚ) (hl : Function.Injective label) :
    InCoNP (BinaryInput.generatedMembershipLanguage Γ d label) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hl]
  exact membershipLanguage_inCoNP Γ d enumeration label

end ImpDichotomy.Complexity

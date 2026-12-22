import ImpDichotomy.Complexity.InputCodec

/-!
# The concrete binary finite-CSP language

The usual input codec of degree zero supplies declarations and named
constraints. The degree-zero query field is ignored. Invalid bit words are
excluded from satisfiability and included in its complement.
-/

namespace ImpDichotomy.Complexity.CSPBinary

def satisfiabilityLanguage {D : Type} (Γ : Language D) : DecisionLanguage :=
  {bits | ∃ q : Input Γ 0, (BinaryInput.inputCodec Γ 0).decode bits = some q ∧ q.instance.Solutions.Nonempty}

def unsatisfiabilityLanguage {D : Type} (Γ : Language D) : DecisionLanguage := (satisfiabilityLanguage Γ)ᶜ

@[simp] theorem encode_mem_satisfiabilityLanguage {D : Type} (Γ : Language D) (q : Input Γ 0) :
    (BinaryInput.inputCodec Γ 0).encode q ∈ satisfiabilityLanguage Γ ↔ q.instance.Solutions.Nonempty := by
  simp [satisfiabilityLanguage]

@[simp] theorem encode_mem_unsatisfiabilityLanguage {D : Type} (Γ : Language D) (q : Input Γ 0) :
    (BinaryInput.inputCodec Γ 0).encode q ∈ unsatisfiabilityLanguage Γ ↔ ¬q.instance.Solutions.Nonempty := by
  classical
  simp [unsatisfiabilityLanguage]

theorem malformed_mem_unsatisfiabilityLanguage {D : Type} (Γ : Language D) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ 0).decode bits = none) : bits ∈ unsatisfiabilityLanguage Γ := by
  simp [unsatisfiabilityLanguage, satisfiabilityLanguage, h]

end ImpDichotomy.Complexity.CSPBinary

import ImpDichotomy.Complexity.MachineFiniteConjunction
import ImpDichotomy.Complexity.TaylorSubdomainInputLanguage
import ImpDichotomy.Complexity.MachineTaylorBinary
import ImpDichotomy.Complexity.IdealMembershipComplexity

/-! # Actual polynomial-time assembly for the full finite-span condition

All nonempty Taylor induced subdomains form a fixed finite family, including
covers strictly larger than endomorphism images. The query and input bytes
are unchanged. The checked restriction theorem gives correctness, and the
actual finite-conjunction compiler combines the actual Taylor membership
machines. Only genuine CSP tractability hypotheses remain explicit below.
-/

namespace ImpDichotomy.Complexity.SpanConditionMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {d : ℕ}

def GoodSubdomain (Γ : Language D) := {A : Finset D // IsTaylorSubdomain Γ A}

omit [DecidableEq D] in
theorem membership_inP_of_restricted_singletonCSPs (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (A : Finset D),IsTaylorSubdomain Γ A →
      InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A)))) :
    InP (BinaryInput.membershipLanguage Γ d label) := by
  classical
  letI : Finite (GoodSubdomain Γ) := Finite.of_injective
    (fun A : GoodSubdomain Γ => A.val) Subtype.val_injective
  letI : Fintype (GoodSubdomain Γ) := Fintype.ofFinite _
  let languages : GoodSubdomain Γ → DecisionLanguage := fun A =>
    BinaryInput.membershipLanguage (Γ.induced A.val) d (fun a => label a.val)
  have hP (A : GoodSubdomain Γ) : InP (languages A) :=
    TaylorBinaryMachine.membership_inP_of_singletonCSP_inP (Γ.induced A.val) (Fintype.equivFin A.val)
      (fun a => label a.val) A.property.2 (hCSP A.val A.property)
  have hall := InP.finiteForall languages hP
  have heq : {bits | ∀ A : GoodSubdomain Γ,bits ∈ languages A}=BinaryInput.membershipLanguage Γ d label := by
    ext bits
    change (∀ A : GoodSubdomain Γ,bits ∈ BinaryInput.membershipLanguage (Γ.induced A.val) d (fun a => label a.val)) ↔ _
    rw [TaylorSubdomainBinary.membershipLanguage_iff_all_restrictions (Γ := Γ) label hspan bits]
    constructor
    · intro h A hA
      exact h ⟨A,hA⟩
    · intro h A
      exact h A.val A.property
  rw [heq] at hall
  exact hall

omit [DecidableEq D] in
/-- The remaining positive source theorem is stated in the concrete binary
CSP model, for actual finite nonempty Taylor languages. -/
theorem membership_inP_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    InP (BinaryInput.membershipLanguage Γ d label) := by
  classical
  apply membership_inP_of_restricted_singletonCSPs Γ label hspan
  intro A hA
  obtain ⟨a,ha⟩ := hA.1
  letI : Nonempty A := ⟨⟨a,ha⟩⟩
  exact hCSP A (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A))
    ((NumberedSingletons.hasTaylor_language_iff (Γ.induced A) (Fintype.equivFin A)).mpr hA.2)

theorem generatedMembership_inP_of_taylorCSP_inP [Nonempty D] (Γ : Language D) (label : D → ℚ)
    (hlabel : Function.Injective label) (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    InP (BinaryInput.generatedMembershipLanguage Γ d label) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hlabel]
  exact membership_inP_of_taylorCSP_inP Γ label hspan hCSP

end ImpDichotomy.Complexity.SpanConditionMachine

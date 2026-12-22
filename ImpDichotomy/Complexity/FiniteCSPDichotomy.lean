import ImpDichotomy.Complexity.DegreeClassification
import ImpDichotomy.Complexity.CoreBitLanguage

/-! # The full core-based finite CSP classification from Taylor tractability

Every finite nonempty template retracts onto an induced core. The exact
binary satisfiability languages are equal under that retraction, including
malformed words. The negative branch uses the checked Cook-Levin source
and actual finite-template reductions. The remaining positive input is
the Taylor tractability theorem under assembly in the concrete solver.
-/

namespace ImpDichotomy.Complexity.FiniteCSPDichotomy

open Reduction

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem dichotomy_of_taylorTractable (hCSP : DegreeClassification.TaylorCSPTractable) (Γ : Language D) :
    ∃ A : Finset D,A.Nonempty ∧ ∃r : endomorphisms Γ,
      (∀a,r.val a∈A) ∧ (∀a∈A,r.val a=a) ∧ IsCore (Γ.induced A) ∧
      ((HasTaylor (Γ.induced A) ∧ InP (CSPBinary.satisfiabilityLanguage Γ)) ∨
        (¬HasTaylor (Γ.induced A) ∧ NPComplete (CSPBinary.satisfiabilityLanguage Γ))) := by
  classical
  obtain ⟨A,hA,r,hr,hfix,hcore⟩ := exists_core_retraction Γ
  obtain ⟨a,ha⟩ := hA
  letI : Nonempty A := ⟨⟨a,ha⟩⟩
  have heq := CSPCoreBinary.satisfiabilityLanguage_eq (Γ := Γ) A r hr
  refine ⟨A,⟨a,ha⟩,r,hr,hfix,hcore,?_⟩
  by_cases ht : HasTaylor (Γ.induced A)
  · apply Or.inl
    refine ⟨ht,?_⟩
    rw [heq]
    exact hCSP A (Γ.induced A) ht
  · apply Or.inr
    refine ⟨ht,?_⟩
    rw [heq]
    exact NegativeDichotomy.core_satisfiability_npComplete (Γ.induced A) (Fintype.equivFin A) hcore ht

end ImpDichotomy.Complexity.FiniteCSPDichotomy

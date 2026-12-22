import ImpDichotomy.Complexity.ImageLearningTerminalCorrectness
import ImpDichotomy.Complexity.TaylorCSPBinaryAssembly
import ImpDichotomy.Complexity.FiniteCSPDichotomy
import ImpDichotomy.Reduction.SingletonCore

/-! # Unconditional machine-certified finite Taylor-CSP tractability

Barto-Kozik supplies the finite special-WNU operation. The actual finite
recursive solver has a polynomial binary TM2 execution certificate and its
local terminal correctness is proved. No CSP decider, induction principle,
round contract or external mathematical theorem remains a premise.
-/

namespace ImpDichotomy.Complexity.TaylorCSPTractability

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D]

theorem inP (Γ : Language D) (hΓ : HasTaylor Γ) : InP (CSPBinary.satisfiabilityLanguage Γ) := by
  obtain ⟨m,hm,w,hpres,hw⟩ := hasTaylor_hasSpecialWeakNearUnanimity Γ hΓ
  exact TaylorCSPBinary.inP_of_specialWNU_terminal Γ w hm hpres hw
    (TaylorSolverBodyMachine.terminalCorrect_of_specialWNU w (by omega) hw hm (CSP.maxLanguageArity Γ))

theorem taylorCSPTractable : DegreeClassification.TaylorCSPTractable := by
  intro E _ _ _ Λ ht
  exact inP Λ ht

end ImpDichotomy.Complexity.TaylorCSPTractability

namespace ImpDichotomy.Complexity.FiniteCSPDichotomy

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem core_dichotomy {k : ℕ} (Γ : Language D) (enumeration : D≃Fin k) (hcore : Reduction.IsCore Γ) :
    (HasTaylor Γ ∧ InP (CSPBinary.satisfiabilityLanguage Γ)) ∨
      (¬HasTaylor Γ ∧ NPComplete (CSPBinary.satisfiabilityLanguage Γ)) := by
  classical
  by_cases ht : HasTaylor Γ
  · exact Or.inl ⟨ht,TaylorCSPTractability.inP Γ ht⟩
  · exact Or.inr ⟨ht,NegativeDichotomy.core_satisfiability_npComplete Γ enumeration hcore ht⟩

theorem numberedSingletons_dichotomy {k : ℕ} (Γ : Language D) (enumeration : D≃Fin k) :
    (HasTaylor (Algorithm.NumberedSingletons.language Γ enumeration) ∧
      InP (CSPBinary.satisfiabilityLanguage (Algorithm.NumberedSingletons.language Γ enumeration))) ∨
    (¬HasTaylor (Algorithm.NumberedSingletons.language Γ enumeration) ∧
      NPComplete (CSPBinary.satisfiabilityLanguage (Algorithm.NumberedSingletons.language Γ enumeration))) :=
  core_dichotomy (Algorithm.NumberedSingletons.language Γ enumeration) enumeration
    (Reduction.isCore_numbered_singletons Γ enumeration)

theorem dichotomy (Γ : Language D) :
    ∃ A : Finset D,A.Nonempty ∧ ∃r : endomorphisms Γ,
      (∀a,r.val a∈A) ∧ (∀a∈A,r.val a=a) ∧ Reduction.IsCore (Γ.induced A) ∧
      ((HasTaylor (Γ.induced A) ∧ InP (CSPBinary.satisfiabilityLanguage Γ)) ∨
        (¬HasTaylor (Γ.induced A) ∧ NPComplete (CSPBinary.satisfiabilityLanguage Γ))) :=
  dichotomy_of_taylorTractable TaylorCSPTractability.taylorCSPTractable Γ

end ImpDichotomy.Complexity.FiniteCSPDichotomy

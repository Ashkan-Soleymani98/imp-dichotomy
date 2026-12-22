import ImpDichotomy.Complexity.TaylorSolverBodyCorrectness
import ImpDichotomy.Complexity.MachineFiniteCSPBinaryCompiler
import ImpDichotomy.Algebra.SpecialWeakNearUnanimity

/-! # The actual binary CSP entry point from terminal-stage correctness

The parser, finite recursion depth, nonlinear/weaker preprocessing and both
equation-learning branches are concrete checked machines. This adapter
isolates the remaining terminal correctness obligation before the final
unconditional Taylor-CSP tractability theorem is assembled.
-/

namespace ImpDichotomy.Complexity.TaylorCSPBinary

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem inP_of_specialWNU_terminal (Γ : Language D) (w : (Fin m→D)→D)
    (hm : 3 ≤ m) (hpres : Preserves Γ w) (hw : IsSpecialWeakNearUnanimity w)
    (hterminal : TaylorSolverBodyMachine.TerminalCorrect w (by omega) (CSP.maxLanguageArity Γ)) :
    InP (CSPBinary.satisfiabilityLanguage Γ) := by
  let domain : D≃Fin (Fintype.card D) := Fintype.equivFin D
  exact FiniteCSPBinaryCompiler.inP_of_layer Γ w hpres
    (TaylorSolverBodyMachine.layer (R := CSP.maxLanguageArity Γ) domain w (by omega))
    (TaylorSolverBodyMachine.layerCorrect_of_terminal domain w (by omega) hw hm hterminal)

theorem inP_of_taylor_terminal (Γ : Language D) (hΓ : HasTaylor Γ)
    (hterminal : ∀ m (w : (Fin m→D)→D) (hm : 3 ≤ m),Preserves Γ w → IsSpecialWeakNearUnanimity w →
      TaylorSolverBodyMachine.TerminalCorrect w (by omega) (CSP.maxLanguageArity Γ)) :
    InP (CSPBinary.satisfiabilityLanguage Γ) := by
  obtain ⟨m,hm,w,hpres,hw⟩ := hasTaylor_hasSpecialWeakNearUnanimity Γ hΓ
  exact inP_of_specialWNU_terminal Γ w hm hpres hw (hterminal m w hm hpres hw)

end ImpDichotomy.Complexity.TaylorCSPBinary

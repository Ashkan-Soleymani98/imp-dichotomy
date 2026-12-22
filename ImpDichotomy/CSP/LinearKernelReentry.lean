import ImpDichotomy.CSP.LinearThreeCorners

/-!
# Linear reentry with quotient-equal ambient backgrounds

The ambient arguments need not be equal as elements, but all except one
have the same actual linear-kernel class.  The actual linear quotient
returns the exceptional input's class, so a linear subuniverse contains
the output.  This is the internal-variable mechanism supplied by the
Omega tags in source 8.14.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} [Finite D] {k : ℕ} {w : (Fin k → D) → D}

theorem IsLinearSubuniverse.operation_mem_of_kernel_background
    {B : Set D} (hB : IsLinearSubuniverse w B) (hk : 2 ≤ k)
    (i : Fin k) (args : Fin k → D) (center : D) (hi : args i ∈ B)
    (hbackground : ∀ j : Fin k, j ≠ i → (linearKernel w).setoid.r (args j) center) :
    w args ∈ B := by
  letI : Nonempty D := ⟨args i⟩
  let c := linearKernel w
  have hlin : IsLinear c.quotientOperation := linearKernel_quotient_isLinear hk
  have htuple : (fun j => c.quotientHom (args j)) =
      oneException (c.quotientHom center) (c.quotientHom (args i)) i := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [oneException]
    · simp only [oneException, if_neg hji]
      exact Quotient.sound (hbackground j hji)
  have heq : c.quotientHom (w args) = c.quotientHom (args i) := by
    rw [c.quotientHom.map_operation, htuple]
    exact hlin.pointed_eq i _ _
  exact hB.2 (args i) hi _ (c.setoid.symm (Quotient.exact heq))

end ImpDichotomy.CSP.AlgebraicReductions

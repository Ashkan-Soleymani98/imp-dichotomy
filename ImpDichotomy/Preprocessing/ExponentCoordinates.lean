import ImpDichotomy.Preprocessing.CoveredCheck
import ImpDichotomy.FiniteMonomials
import ImpDichotomy.LinearAlgebra.Echelon

/-!
# Computable bounded-exponent coordinates

The finite preprocessing matrix uses functions with values in `Fin (d+1)`
whose total mass is at most `d`. The equivalence to the paper's bounded
Finsupp monomials is used only in the correctness proof.
-/

namespace ImpDichotomy.Preprocessing

open LinearAlgebra
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev ExponentCoordinate (D : Type) [Fintype D] (d : ℕ) :=
  {a : D → Fin (d + 1) // ∑ x : D, (a x).val ≤ d}

noncomputable def monomialExponentEquiv (d : ℕ) : BoundedMonomial D d ≃ ExponentCoordinate D d where
  toFun a := ⟨fun x => ⟨a.val x, Nat.lt_succ_of_le (boundedMonomial_apply_le a x)⟩, by
    simpa [Finsupp.sum_fintype] using a.property⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun x => (a.val x).val), by
    simpa [Finsupp.sum_fintype] using a.property⟩
  left_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro x
    rfl
  right_inv a := by
    apply Subtype.ext
    funext x
    apply Fin.ext
    rfl

def exponentVector (d : ℕ) (label : D → ℚ) (e : D → D) : ExponentCoordinate D d → ℚ :=
  fun a => ∏ x : D, label (e x) ^ (a.val x).val

omit [DecidableEq D] in
theorem exponentVector_monomial (d : ℕ) (label : D → ℚ) (e : D → D)
    (a : BoundedMonomial D d) :
    exponentVector d label e (monomialExponentEquiv d a) = evaluationVector d label e a := by
  symm
  change a.val.prod (fun x m => label (e x) ^ m) = ∏ x : D, label (e x) ^ a.val x
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

noncomputable def coordinateLinearEquiv (d : ℕ)
    (e : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d))) :
    (BoundedMonomial D d → ℚ) ≃ₗ[ℚ] Row (Fintype.card (ExponentCoordinate D d)) := by
  let f := (monomialExponentEquiv (D := D) d).trans e
  exact {
    toFun := fun v i => v (f.symm i)
    invFun := fun r a => r (f a)
    left_inv := by intro v; funext a; simp only [Equiv.symm_apply_apply]
    right_inv := by intro r; funext i; simp only [Equiv.apply_symm_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem coordinateLinearEquiv_evaluationVector (d : ℕ)
    (e : ExponentCoordinate D d ≃ Fin (Fintype.card (ExponentCoordinate D d)))
    (label : D → ℚ) (f : D → D) :
    coordinateLinearEquiv d e (evaluationVector d label f) =
      fun i => exponentVector d label f (e.symm i) := by
  funext i
  change evaluationVector d label f ((monomialExponentEquiv d).symm (e.symm i)) = _
  simpa only [Equiv.apply_symm_apply] using
    (exponentVector_monomial d label f ((monomialExponentEquiv d).symm (e.symm i))).symm

end ImpDichotomy.Preprocessing

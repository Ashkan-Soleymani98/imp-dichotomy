import ImpDichotomy.Algorithm.FiniteTaylorMembership

/-! # Concrete coefficients of the checked sparse indicator query

Only the block whose support equals a term's actual factor support contributes
to a coordinate coefficient. On that block, the coefficient is the original
term coefficient times its repeated-factor local value. These identities use
the actual finite indicator coordinate bijection.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra ImpDichotomy.Complexity
open scoped BigOperators

variable {n k d : ℕ} {D : Type}

theorem finiteIndicator_basis_apply (domain : D ≃ Fin k) (S T : SmallSupport (Fin n) d)
    (a : S.val → D) (b : T.val → D) :
    finiteIndicatorCoordinatesEquiv domain d
      (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩) 1) T b =
        if finiteIndicatorCoordinateEquiv domain d ⟨T,b⟩ =
          finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩ then 1 else 0 := by
  classical
  change (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩) (1:ℚ) :
    Row (finiteIndicatorCoordinates (n := n) domain d).length)
      (finiteIndicatorCoordinateEquiv domain d ⟨T,b⟩) = _
  simp only [Pi.single_apply]

theorem sparseTermFunctional_basis_same (domain : D ≃ Fin k) (label : D → ℚ)
    (t : Term (Fin n) d) (a : (sparseTermSupport t).val → D) :
    sparseTermFunctional domain label t (finiteIndicatorCoordinatesEquiv domain d
      (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨sparseTermSupport t,a⟩) 1)) =
      t.coefficient.value*sparseTermLocalValue label t a := by
  classical
  let S := sparseTermSupport t
  let e := finiteAssignmentIndex domain S.val
  simp only [sparseTermFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  simp_rw [finiteIndicator_basis_apply]
  rw [Finset.sum_eq_single (e a)]
  · change t.coefficient.value * sparseTermLocalValue label t (e.symm (e a)) *
      (if finiteIndicatorCoordinateEquiv domain d ⟨S,e.symm (e a)⟩ =
        finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩ then 1 else 0) = _
    rw [e.symm_apply_apply, if_pos rfl, mul_one]
  · intro i _ hi
    have hlocal : e.symm i ≠ a := by
      intro h
      exact hi (by simpa using congrArg e h)
    have hpair : (⟨S,e.symm i⟩ : IndicatorCoordinate (Fin n) D d) ≠ ⟨S,a⟩ := by
      intro h
      exact hlocal (by cases h; rfl)
    have hcode : finiteIndicatorCoordinateEquiv domain d ⟨S,e.symm i⟩ ≠
        finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩ := fun h => hpair ((finiteIndicatorCoordinateEquiv domain d).injective h)
    change t.coefficient.value * sparseTermLocalValue label t (e.symm i) *
      (if finiteIndicatorCoordinateEquiv domain d ⟨S,e.symm i⟩ =
        finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩ then 1 else 0) = 0
    rw [if_neg hcode, mul_zero]
  · simp

theorem sparseTermFunctional_basis_different (domain : D ≃ Fin k) (label : D → ℚ)
    (t : Term (Fin n) d) (S : SmallSupport (Fin n) d) (a : S.val → D)
    (hS : sparseTermSupport t ≠ S) :
    sparseTermFunctional domain label t (finiteIndicatorCoordinatesEquiv domain d
      (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩) 1)) = 0 := by
  classical
  simp only [sparseTermFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  simp_rw [finiteIndicator_basis_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hpair : (⟨sparseTermSupport t,(finiteAssignmentIndex domain (sparseTermSupport t).val).symm i⟩ :
      IndicatorCoordinate (Fin n) D d) ≠ ⟨S,a⟩ := by
    intro h
    exact hS (congrArg Sigma.fst h)
  have hcode : finiteIndicatorCoordinateEquiv domain d
      ⟨sparseTermSupport t,(finiteAssignmentIndex domain (sparseTermSupport t).val).symm i⟩ ≠
      finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩ := fun h => hpair ((finiteIndicatorCoordinateEquiv domain d).injective h)
  rw [if_neg hcode, mul_zero]

def sparseTermCoordinateCoefficient (label : D → ℚ) (t : Term (Fin n) d)
    (S : SmallSupport (Fin n) d) (a : S.val → D) : ℚ :=
  if h : sparseTermSupport t = S then
    t.coefficient.value*sparseTermLocalValue label t (fun x =>
      a ⟨x.val, by rw [← congrArg Subtype.val h]; exact x.property⟩)
  else 0

theorem sparseTermFunctional_basis (domain : D ≃ Fin k) (label : D → ℚ)
    (t : Term (Fin n) d) (S : SmallSupport (Fin n) d) (a : S.val → D) :
    sparseTermFunctional domain label t (finiteIndicatorCoordinatesEquiv domain d
      (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩) 1)) =
      sparseTermCoordinateCoefficient label t S a := by
  classical
  by_cases h : sparseTermSupport t = S
  · subst S
    rw [sparseTermCoordinateCoefficient, dif_pos rfl]
    exact sparseTermFunctional_basis_same domain label t a
  · rw [sparseTermCoordinateCoefficient, dif_neg h]
    exact sparseTermFunctional_basis_different domain label t S a h

theorem finiteSparseQueryRow_coordinate (domain : D ≃ Fin k) (label : D → ℚ)
    (f : SparsePolynomial (Fin n) d) (S : SmallSupport (Fin n) d) (a : S.val → D) :
    finiteSparseQueryRow domain label f (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩) =
      (f.terms.map (fun t => sparseTermCoordinateCoefficient label t S a)).sum := by
  change (f.terms.map (fun t => sparseTermFunctional domain label t
    (finiteIndicatorCoordinatesEquiv domain d (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩) 1)))).sum = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact sparseTermFunctional_basis domain label t S a

end ImpDichotomy.Algorithm

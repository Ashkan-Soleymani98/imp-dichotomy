import ImpDichotomy.Algorithm.Membership
import ImpDichotomy.LinearAlgebra.KernelTest

/-!
# Rational rank testing for the paper's explicit ideal-membership equations

Finite sigma coordinates flatten the actual indicator space and enumerate every
row of the assembled component equations. The resulting finite rational rows
and query are passed to the executable elimination program.

The data constructors in this file are noncomputable: finite enumerations and
the explicit local systems currently use classical solution projections. The
elimination routine on supplied rational rows is executable. This distinction
does not provide a machine running-time bound for constructing the equations.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra
open scoped BigOperators

variable {X D : Type} [Fintype X] [Fintype D]

abbrev IndicatorCoordinate (X D : Type) (d : ℕ) :=
  (S : SmallSupport X d) × (S.val → D)

noncomputable def indicatorColumnCount (X D : Type) [Fintype X] [Fintype D] (d : ℕ) : ℕ := by
  classical
  exact Fintype.card (IndicatorCoordinate X D d)

theorem indicatorColumnCount_eq_sum (d : ℕ) :
    indicatorColumnCount X D d =
      ∑ S : SmallSupport X d, (Fintype.card D) ^ S.val.card := by
  classical
  simp [indicatorColumnCount, IndicatorCoordinate, Fintype.card_sigma]

/-- A finite coordinate vector is precisely a family of indicator blocks. -/
noncomputable def indicatorCoordinatesEquiv (d : ℕ) :
    Row (indicatorColumnCount X D d) ≃ₗ[ℚ] IndicatorSpace X D d := by
  classical
  let e := Fintype.equivFin (IndicatorCoordinate X D d)
  exact {
    toFun := fun v S a => v (e ⟨S, a⟩)
    invFun := fun z i => z (e.symm i).1 (e.symm i).2
    left_inv := by intro v; funext i; simp
    right_inv := by
      intro z
      funext S a
      exact congrArg (fun c : IndicatorCoordinate X D d => z c.1 c.2)
        (e.symm_apply_apply ⟨S, a⟩)
    map_add' := by intro u v; rfl
    map_smul' := by intro c v; rfl
  }

/-- The coefficient row of a linear functional in the standard finite basis. -/
def functionalRow {n : ℕ} (f : Row n →ₗ[ℚ] ℚ) : Row n :=
  fun i => f (Pi.single i 1)

theorem rowDot_functionalRow {n : ℕ} (f : Row n →ₗ[ℚ] ℚ) (v : Row n) :
    rowDot (functionalRow f) v = f v := by
  classical
  have hv : (∑ i : Fin n, v i • (Pi.single i 1 : Row n)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    rowDot (functionalRow f) v = ∑ i : Fin n, v i * f (Pi.single i 1) := by
      simp only [rowDot, dotProduct, functionalRow, mul_comm]
    _ = f (∑ i : Fin n, v i • (Pi.single i 1 : Row n)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = f v := congrArg f hv

abbrev EquationCoordinate {d : ℕ} {R : Set (X → D)} (L : LocalEquationData d R) :=
  (S : SmallSupport X d) × (T : SmallSupport X d) × Fin (L.rowCount S T)

def assembledCoordinateFunctional {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) (c : EquationCoordinate L) :
    IndicatorSpace X D d →ₗ[ℚ] ℚ :=
  (LinearMap.proj c.2.2).comp ((LinearMap.proj c.2.1).comp
    ((LinearMap.proj c.1).comp (assembledSystem L)))

/-- Every actual assembled equation, expressed in the flattened input coordinates. -/
noncomputable def assembledRows {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) : List (Row (indicatorColumnCount X D d)) := by
  classical
  exact List.ofFn (fun i : Fin (Fintype.card (EquationCoordinate L)) =>
    functionalRow ((assembledCoordinateFunctional L
      ((Fintype.equivFin (EquationCoordinate L)).symm i)).comp
        (indicatorCoordinatesEquiv d).toLinearMap))

theorem assembledRows_length {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) :
    (assembledRows L).length = ∑ S : SmallSupport X d, ∑ T : SmallSupport X d, L.rowCount S T := by
  classical
  simp [assembledRows, EquationCoordinate, Fintype.card_sigma]

theorem assembledRows_vanish_iff {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) (v : Row (indicatorColumnCount X D d)) :
    (∀ r ∈ assembledRows L, rowDot r v = 0) ↔
      assembledSystem L (indicatorCoordinatesEquiv d v) = 0 := by
  classical
  rw [assembledRows, List.forall_mem_ofFn_iff]
  simp only [rowDot_functionalRow, LinearMap.comp_apply]
  constructor
  · intro h
    funext S T i
    have hc := h (Fintype.equivFin (EquationCoordinate L) ⟨S, T, i⟩)
    have he := congrArg
      (fun c : EquationCoordinate L =>
        assembledSystem L (indicatorCoordinatesEquiv d v) c.1 c.2.1 c.2.2)
      ((Fintype.equivFin (EquationCoordinate L)).symm_apply_apply ⟨S, T, i⟩)
    exact he.symm.trans hc
  · intro h i
    let c := (Fintype.equivFin (EquationCoordinate L)).symm i
    exact congrFun (congrFun (congrFun h c.1) c.2.1) c.2.2

/-- Flatten the query functional by evaluating it on the finite coordinate basis. -/
noncomputable def flattenedQuery (d : ℕ) (q : IndicatorSpace X D d →ₗ[ℚ] ℚ) :
    Row (indicatorColumnCount X D d) :=
  functionalRow (q.comp (indicatorCoordinatesEquiv d).toLinearMap)

@[simp]
theorem rowDot_flattenedQuery (d : ℕ) (q : IndicatorSpace X D d →ₗ[ℚ] ℚ)
    (v : Row (indicatorColumnCount X D d)) :
    rowDot (flattenedQuery d q) v = q (indicatorCoordinatesEquiv d v) :=
  rowDot_functionalRow _ v

noncomputable def assembledRankCheck {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) (q : IndicatorSpace X D d →ₗ[ℚ] ℚ) : Bool :=
  kernelAnnihilationCheck (assembledRows L) (flattenedQuery d q)

theorem assembledRankCheck_eq_true_iff {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) (q : IndicatorSpace X D d →ₗ[ℚ] ℚ) :
    assembledRankCheck L q = true ↔
      ∀ z : IndicatorSpace X D d, assembledSystem L z = 0 → q z = 0 := by
  rw [assembledRankCheck, kernelAnnihilationCheck_eq_true_iff]
  simp only [assembledRows_vanish_iff, rowDot_flattenedQuery]
  constructor
  · intro h z hz
    obtain ⟨v, rfl⟩ := (indicatorCoordinatesEquiv d).surjective z
    exact h v hz
  · intro h v hv
    exact h (indicatorCoordinatesEquiv d v) hv

/-- Apply verified rational elimination to the actual explicit component system. -/
noncomputable def explicitRankMembershipCheck {Γ : Language D} (d : ℕ)
    (P : Instance Γ X) (label : D → ℚ) (f : MvPolynomial X ℚ)
    (hf : f.totalDegree ≤ d) : Bool :=
  assembledRankCheck (explicitLocalEquationData d P.Solutions)
    (indicatorQueryFunctional d label f hf)

/-- The executable rank backend returns the exact ideal-membership answer once
the actual equation data have been constructed, under a prime cyclic operation. -/
theorem explicitRankMembershipCheck_eq_true_iff {p : ℕ} [Fact p.Prime]
    {Γ : Language D} (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t) (P : Instance Γ X)
    (label : D → ℚ) (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    explicitRankMembershipCheck d P label f hf = true ↔ f ∈ P.vanishingIdeal label := by
  rw [explicitRankMembershipCheck, assembledRankCheck_eq_true_iff]
  exact (mem_ideal_iff_explicitSystem_test d t hcyc hidem ht P label f hf).symm

end ImpDichotomy.Algorithm

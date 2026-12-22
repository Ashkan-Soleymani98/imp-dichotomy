import ImpDichotomy.Algorithm.FiniteEvaluationBasis

/-! # Exact polynomial interpretation of the explicit coefficient coordinates -/

namespace ImpDichotomy.Algorithm

open Complexity Reconstruction LinearAlgebra
open scoped BigOperators

variable {X D : Type} {n d : ℕ}

theorem monomialPolynomial_eq_monomial [DecidableEq X] (xs : List X) :
    monomialPolynomial xs = MvPolynomial.monomial (xs : Multiset X).toFinsupp (1 : ℚ) := by
  induction xs with
  | nil => simp [monomialPolynomial]
  | cons x xs ih =>
    rw [monomialPolynomial, ih]
    rw [show ((x :: xs : List X) : Multiset X) = ({x} : Multiset X) + (xs : Multiset X) from rfl,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    change MvPolynomial.monomial (Finsupp.single x 1) 1 * MvPolynomial.monomial _ 1 = _
    rw [MvPolynomial.monomial_mul, one_mul]

noncomputable def coefficientPolynomialMap (n d : ℕ) :
    Row (finiteMonomials n d).length →ₗ[ℚ] MvPolynomial (Fin n) ℚ :=
  ∑ i : Fin (finiteMonomials n d).length,
    (MvPolynomial.monomial ((finiteMonomialIndex n d).symm i).val).comp (LinearMap.proj i)

theorem coefficientPolynomialMap_eq_query (q : Row (finiteMonomials n d).length) :
    coefficientPolynomialMap n d q = (coefficientQuery q).toMvPolynomial := by
  simp only [coefficientPolynomialMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    coefficientQuery, SparsePolynomial.toMvPolynomial, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_def, Term.toMvPolynomial, RationalCoefficient.value_ofRat, monomialTerm,
    monomialPolynomial_eq_monomial, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp,
    MvPolynomial.C_mul_monomial, mul_one]

theorem coefficientPolynomialMap_degree (q : Row (finiteMonomials n d).length) :
    (coefficientPolynomialMap n d q).totalDegree ≤ d := by
  rw [coefficientPolynomialMap_eq_query]
  exact SparsePolynomial.totalDegree_toMvPolynomial_le _

theorem coefficientPolynomialMap_coeff (q : Row (finiteMonomials n d).length)
    (α : BoundedMonomial (Fin n) d) :
    (coefficientPolynomialMap n d q).coeff α.val = q (finiteMonomialIndex n d α) := by
  classical
  simp only [coefficientPolynomialMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (finiteMonomialIndex n d α)]
  · simp
  · intro i _ hi
    have hne : ((finiteMonomialIndex n d).symm i).val ≠ α.val := by
      intro heq
      apply hi
      have h := congrArg (finiteMonomialIndex n d) (Subtype.ext heq)
      simpa using h
    simp [hne]
  · simp

theorem coefficientPolynomialMap_injective : Function.Injective (coefficientPolynomialMap n d) := by
  intro q r h
  funext i
  have hc := congrArg (fun f : MvPolynomial (Fin n) ℚ => f.coeff ((finiteMonomialIndex n d).symm i).val) h
  simpa only [coefficientPolynomialMap_coeff, Equiv.apply_symm_apply] using hc

theorem coefficientPolynomialMap_surjective_bounded (f : MvPolynomial (Fin n) ℚ) (hf : f.totalDegree ≤ d) :
    ∃ q : Row (finiteMonomials n d).length, coefficientPolynomialMap n d q = f := by
  classical
  let q : Row (finiteMonomials n d).length := fun i => f.coeff ((finiteMonomialIndex n d).symm i).val
  refine ⟨q, ?_⟩
  apply MvPolynomial.ext
  intro α
  by_cases hα : α.sum (fun _ k => k) ≤ d
  · rw [coefficientPolynomialMap_coeff q ⟨α, hα⟩]
    simp only [q, Equiv.symm_apply_apply]
  · have hz (g : MvPolynomial (Fin n) ℚ) (hg : g.totalDegree ≤ d) : g.coeff α = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hα ((MvPolynomial.le_totalDegree hmem).trans hg)
    rw [hz _ (coefficientPolynomialMap_degree q), hz f hf]

theorem coefficientPolynomialMap_eval (q : Row (finiteMonomials n d).length)
    (label : D → ℚ) (φ : Fin n → D) :
    evaluate label φ (coefficientPolynomialMap n d q) =
      rowDot q (finiteMonomialEvaluation d label φ) := by
  rw [coefficientPolynomialMap_eq_query]
  exact (SparsePolynomial.eval_toMvPolynomial _ _).trans (coefficientQuery_value q label φ)

theorem mem_coefficientPolynomialMap_ideal_iff [Fintype D] (label : D → ℚ) (R : Set (Fin n → D))
    (f : MvPolynomial (Fin n) ℚ) :
    f ∈ ((rowDotForm (finiteMonomials n d).length).orthogonal
      ((numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap)).map
        (coefficientPolynomialMap n d) ↔
      f.totalDegree ≤ d ∧ ∀ φ ∈ R, evaluate label φ f = 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨coefficientPolynomialMap_degree q, ?_⟩
    have h := (mem_idealCoefficientSpace_iff label R q).mp hq
    intro φ hφ
    rw [coefficientPolynomialMap_eq_query]
    exact (SparsePolynomial.eval_toMvPolynomial _ _).trans (h φ hφ)
  · rintro ⟨hf, hvan⟩
    obtain ⟨q, hq⟩ := coefficientPolynomialMap_surjective_bounded f hf
    refine ⟨q, (mem_idealCoefficientSpace_iff label R q).mpr ?_, hq⟩
    intro φ hφ
    rw [← SparsePolynomial.eval_toMvPolynomial, ← coefficientPolynomialMap_eq_query, hq]
    exact hvan φ hφ

theorem polynomialBasis_linearIndependent (bs : List (PivotRow (finiteMonomials n d).length))
    (hbs : Echelon bs) :
    LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) := by
  simp only [← coefficientPolynomialMap_eq_query]
  exact (echelon_linearIndependent hbs).map' (coefficientPolynomialMap n d)
    (LinearMap.ker_eq_bot.mpr coefficientPolynomialMap_injective)

theorem polynomialBasis_span_iff [Fintype D] (label : D → ℚ) (R : Set (Fin n → D))
    (bs : List (PivotRow (finiteMonomials n d).length))
    (hbs : pivotSpan bs = (rowDotForm (finiteMonomials n d).length).orthogonal
      ((numericalSpan d label R).comap (finiteNumericalCoordinatesEquiv n d).toLinearMap))
    (f : MvPolynomial (Fin n) ℚ) :
    f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length =>
      (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
      f.totalDegree ≤ d ∧ ∀ φ ∈ R, evaluate label φ f = 0 := by
  rw [← mem_coefficientPolynomialMap_ideal_iff, ← hbs, pivotSpan_eq_span_range, Submodule.map_span,
    ← Set.range_comp]
  simp only [Function.comp_def, coefficientPolynomialMap_eq_query]

end ImpDichotomy.Algorithm

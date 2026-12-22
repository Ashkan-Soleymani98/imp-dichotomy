import ImpDichotomy.Algorithm.FinitePolynomialCoordinates
import ImpDichotomy.LinearAlgebra.LeadingPivots
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! # Leading monomials in decreasing ordered coefficient coordinates

The coordinate equivalence is explicit and may be supplied by a proved
decreasing grlex enumeration. Every echelon pivot is exactly a leading
monomial of its row polynomial; all nonzero span elements lead at pivots.
-/

namespace ImpDichotomy.Algorithm.OrderedPolynomialCoordinates

open LinearAlgebra
open scoped MonomialOrder

variable {n d M : ℕ}

def reindex (e : Fin M ≃ BoundedMonomial (Fin n) d) :
    Row M ≃ₗ[ℚ] Row (finiteMonomials n d).length :=
  LinearEquiv.funCongrLeft ℚ ℚ ((finiteMonomialIndex n d).symm.trans e.symm)

noncomputable def polynomialMap (e : Fin M ≃ BoundedMonomial (Fin n) d) :
    Row M →ₗ[ℚ] MvPolynomial (Fin n) ℚ := (coefficientPolynomialMap n d).comp (reindex e).toLinearMap

theorem coeff_polynomialMap (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) (i : Fin M) :
    (polynomialMap e r).coeff (e i).val = r i := by
  rw [polynomialMap, LinearMap.comp_apply, coefficientPolynomialMap_coeff]
  change r (e.symm ((finiteMonomialIndex n d).symm (finiteMonomialIndex n d (e i)))) = _
  simp

theorem degree_polynomialMap (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    (polynomialMap e r).totalDegree ≤ d := coefficientPolynomialMap_degree _

theorem polynomialMap_injective (e : Fin M ≃ BoundedMonomial (Fin n) d) : Function.Injective (polynomialMap e) :=
  coefficientPolynomialMap_injective.comp (reindex e).injective

theorem polynomialMap_surjective_bounded (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (f : MvPolynomial (Fin n) ℚ) (hf : f.totalDegree ≤ d) : ∃ r : Row M, polynomialMap e r = f := by
  obtain ⟨q,hq⟩ := coefficientPolynomialMap_surjective_bounded f hf
  refine ⟨(reindex e).symm q, ?_⟩
  change coefficientPolynomialMap n d (reindex e ((reindex e).symm q)) = _
  rw [LinearEquiv.apply_symm_apply, hq]

theorem polynomialMap_ne_zero (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) (hr : r ≠ 0) :
    polynomialMap e r ≠ 0 := by
  intro h
  apply hr
  apply polynomialMap_injective e
  simpa only [map_zero] using h

theorem leading_degree_of_first (m : MonomialOrder (Fin n))
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (r : Row M) (p : Fin M) (hp : r p ≠ 0) (hz : ∀ j < p, r j = 0) :
    m.degree (polynomialMap e r) = (e p).val := by
  have hupper : m.degree (polynomialMap e r) ≼[m] (e p).val := by
    apply m.degree_le_iff.mpr
    intro c hc
    let α : BoundedMonomial (Fin n) d := ⟨c, (MvPolynomial.le_totalDegree hc).trans (degree_polynomialMap e r)⟩
    let i := e.symm α
    have he : (e i).val = c := congrArg Subtype.val (e.apply_symm_apply α)
    have hne : r i ≠ 0 := by
      rw [← coeff_polynomialMap e r i, he]
      exact MvPolynomial.mem_support_iff.mp hc
    have hpi : p ≤ i := by
      by_contra h
      exact hne (hz i (lt_of_not_ge h))
    have h := horder.antitone hpi
    simpa only [he] using h
  have hlower : (e p).val ≼[m] m.degree (polynomialMap e r) := by
    apply m.le_degree
    apply MvPolynomial.mem_support_iff.mpr
    rw [coeff_polynomialMap]
    exact hp
  exact m.toSyn.injective (le_antisymm hupper hlower)

theorem leading_degree_pivot (m : MonomialOrder (Fin n))
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val)) (b : PivotRow M) :
    m.degree (polynomialMap e b.row) = (e b.pivot).val :=
  leading_degree_of_first m e horder b.row b.pivot (by rw [b.pivot_one]; exact one_ne_zero) b.zero_before

theorem pivot_monic (m : MonomialOrder (Fin n))
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val)) (b : PivotRow M) :
    m.Monic (polynomialMap e b.row) := by
  change (polynomialMap e b.row).coeff (m.degree (polynomialMap e b.row)) = 1
  rw [leading_degree_pivot m e horder, coeff_polynomialMap, b.pivot_one]

theorem leading_monomials_of_span (m : MonomialOrder (Fin n))
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (bs : List (PivotRow M)) (hbs : Echelon bs) (α : Fin n →₀ ℕ) :
    (∃ b ∈ bs, (e b.pivot).val = α) ↔
      ∃ f ∈ (pivotSpan bs).map (polynomialMap e), f ≠ 0 ∧ m.degree f = α := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨polynomialMap e b.row, ?_, polynomialMap_ne_zero e b.row b.ne_zero, leading_degree_pivot m e horder b⟩
    exact ⟨b.row, row_mem_rowSpan (List.mem_map.mpr ⟨b,hb,rfl⟩), rfl⟩
  · rintro ⟨f,⟨r,hr,rfl⟩,hne,hα⟩
    have hrne : r ≠ 0 := by intro h; exact hne (by rw [h,map_zero])
    obtain ⟨b,hb,hpivot⟩ := leading_pivot_of_mem_span bs hbs r hr hrne
    refine ⟨b,hb,?_⟩
    have heq := leading_degree_of_first m e horder r (normalizeRow r hrne).pivot
      (normalizeRow_pivot_ne_zero r hrne) (fun j hj => row_zero_before_normalize r hrne j hj)
    rw [hpivot] at heq
    exact heq.symm.trans hα

end ImpDichotomy.Algorithm.OrderedPolynomialCoordinates

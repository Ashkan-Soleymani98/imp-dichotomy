import ImpDichotomy.Algorithm.ReducedGroebnerCharacterization
import Mathlib.RingTheory.MvPolynomial.Groebner

/-! # Existence, generation and degree-bounded division for the reduced basis

The intrinsic characterization really is a finite Gröbner basis of the full
ideal: every minimal initial exponent is represented, and the division
remainder of an ideal element vanishes. None of these properties is assumed
as an interface to the truncated conversion.
-/

namespace ImpDichotomy.Algorithm.Groebner

open LinearAlgebra OrderedPolynomialCoordinates
open scoped MonomialOrder

variable {n d : ℕ}

theorem exists_rows_for_truncated_space (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) :
    ∃ rows : List (Row M), (rowSpan rows).map (polynomialMap e) = truncatedIdealSpace I d := by
  classical
  let W := (truncatedIdealSpace I d).comap (polynomialMap e)
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  refine ⟨s.toList,?_⟩
  have hrow : rowSpan s.toList = W := by simpa only [rowSpan, Finset.mem_toList, Set.setOf_mem_eq] using hs
  rw [hrow]
  apply le_antisymm
  · rintro f ⟨r,hr,rfl⟩
    exact hr
  · intro f hf
    obtain ⟨r,hr⟩ := polynomialMap_surjective_bounded e f hf.2
    exact ⟨r, by change polynomialMap e r ∈ truncatedIdealSpace I d; rw [hr]; exact hf, hr⟩

theorem exists_reduced_polynomial (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) {α : Fin n →₀ ℕ}
    (hα : MinimalInitialExponent m I α) : ∃ f ∈ reducedGroebnerSet m I, m.degree f = α := by
  classical
  let d := α.degree
  let e := orderedMonomialEquiv m d
  obtain ⟨rows,hrows⟩ := exists_rows_for_truncated_space e I
  let bs := reducedRowReduce rows
  have hbs : Reduced bs := reducedRowReduce_reduced rows
  have hspan : (pivotSpan bs).map (polynomialMap e) = truncatedIdealSpace I d := by
    rw [show pivotSpan bs = rowSpan rows from reducedRowReduce_span rows]
    exact hrows
  let a : BoundedMonomial (Fin n) d := ⟨α,le_rfl⟩
  obtain ⟨b,hb,hba⟩ := (pivots_iff_initial m hdegree e (orderedMonomialEquiv_strictAnti m d) I bs hbs.1 hspan a).mpr
    ((monomial_mem_initialIdeal_iff m I α).mpr hα.1)
  have hl : m.degree (polynomialMap e b.row) = α :=
    (leading_degree_pivot m e (orderedMonomialEquiv_strictAnti m d) b).trans hba
  refine ⟨polynomialMap e b.row,?_,hl⟩
  exact ⟨reduced_row_mem_ideal m e I bs hspan b hb, polynomialMap_ne_zero e _ b.ne_zero,
    pivot_monic m e (orderedMonomialEquiv_strictAnti m d) b, by rw [hl]; exact hα,
    reduced_row_standardTail m hdegree e (orderedMonomialEquiv_strictAnti m d) I bs hbs hspan b hb⟩

theorem initialExponent_iff_reduced_divisor (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (α : Fin n →₀ ℕ) :
    initialExponent m I α ↔ ∃ g ∈ reducedGroebnerSet m I, m.degree g ≤ α := by
  constructor
  · intro h
    obtain ⟨β,hβα,hβ⟩ := exists_minimal_initial_le m I h
    obtain ⟨g,hg,hgβ⟩ := exists_reduced_polynomial m hdegree I hβ
    exact ⟨g,hg,by rw [hgβ]; exact hβα⟩
  · rintro ⟨g,hg,hle⟩
    exact ⟨g,hg.1,hg.2.1,hle⟩

theorem no_nonzero_standard_ideal_element (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) {r : MvPolynomial (Fin n) ℚ}
    (hr : r ∈ I) (hstandard : ∀ α ∈ r.support, ¬ initialExponent m I α) : r = 0 := by
  by_contra h
  exact hstandard (m.degree r) (m.degree_mem_support h) ⟨r,hr,h,le_rfl⟩

theorem division_remainder_zero (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) {f r : MvPolynomial (Fin n) ℚ}
    (hf : f ∈ I) (q : reducedGroebnerSet m I →₀ MvPolynomial (Fin n) ℚ)
    (heq : f = Finsupp.linearCombination _ (fun g : reducedGroebnerSet m I => g.val) q + r)
    (hrem : ∀ α ∈ r.support, ∀ g ∈ reducedGroebnerSet m I, ¬ m.degree g ≤ α) : r = 0 := by
  have hsum : Finsupp.linearCombination _ (fun g : reducedGroebnerSet m I => g.val) q ∈ I := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact I.sum_mem (fun g _ => I.mul_mem_left _ g.property.1)
  have hr : r ∈ I := by
    have h := I.sub_mem hf hsum
    rwa [heq, add_sub_cancel_left] at h
  apply no_nonzero_standard_ideal_element m I hr
  intro α hα hin
  obtain ⟨g,hg,hle⟩ := (initialExponent_iff_reduced_divisor m hdegree I α).mp hin
  exact hrem α hα g hg hle

theorem reduced_division (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) {f : MvPolynomial (Fin n) ℚ} (hf : f ∈ I) :
    ∃ q : reducedGroebnerSet m I →₀ MvPolynomial (Fin n) ℚ,
      f = Finsupp.linearCombination _ (fun g : reducedGroebnerSet m I => g.val) q ∧
      ∀ g : reducedGroebnerSet m I, m.degree (g.val * q g) ≼[m] m.degree f := by
  obtain ⟨q,r,heq,hbound,hrem⟩ := m.div_set
    (B := reducedGroebnerSet m I) (fun g hg => by rw [hg.2.2.1]; exact isUnit_one) f
  have hr := division_remainder_zero m hdegree I hf q heq hrem
  exact ⟨q,by simpa only [hr,add_zero] using heq,hbound⟩

theorem ideal_span_reducedGroebnerSet (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) : Ideal.span (reducedGroebnerSet m I) = I := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (fun _ hf => hf.1)
  · intro f hf
    obtain ⟨q,hq,_⟩ := reduced_division m hdegree I hf
    rw [hq,Finsupp.linearCombination_apply,Finsupp.sum]
    exact (Ideal.span (reducedGroebnerSet m I)).sum_mem
      (fun g _ => Ideal.mul_mem_left _ _ (Ideal.subset_span g.property))

theorem grlex_reduced_division_degree_bound (I : Ideal (MvPolynomial (Fin n) ℚ))
    {f : MvPolynomial (Fin n) ℚ} (hf : f ∈ I) (hfd : f.totalDegree ≤ d) :
    ∃ q : reducedGroebnerSet MonomialOrder.degLex I →₀ MvPolynomial (Fin n) ℚ,
      f = Finsupp.linearCombination _ (fun g : reducedGroebnerSet MonomialOrder.degLex I => g.val) q ∧
      ∀ g : reducedGroebnerSet MonomialOrder.degLex I, (g.val * q g).totalDegree ≤ d := by
  obtain ⟨q,hq,hbound⟩ := reduced_division MonomialOrder.degLex
    (fun _ => MvPolynomial.degree_degLexDegree) I hf
  refine ⟨q,hq,fun g => ?_⟩
  have h := Finsupp.DegLex.monotone_degree (hbound g)
  change (MonomialOrder.degLex.degree (g.val * q g)).degree ≤ (MonomialOrder.degLex.degree f).degree at h
  have h' : (g.val * q g).totalDegree ≤ f.totalDegree := by
    simpa only [MvPolynomial.degree_degLexDegree] using h
  exact h'.trans hfd

end ImpDichotomy.Algorithm.Groebner

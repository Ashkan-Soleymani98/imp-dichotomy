import ImpDichotomy.Algorithm.GroebnerInitialIdeal
import ImpDichotomy.LinearAlgebra.ReducedEchelon
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Order.Minimal

/-! # Standard tails and the exact reduced Gröbner truncation

The reduced basis is characterized by its minimal initial exponents, monic
leading coefficients and standard tails. The characterization is unique and
uses the genuine initial ideal. Reduced echelon rows give exactly these
polynomials after the divisibility filter of paper Lemma 7.1.
-/

namespace ImpDichotomy.Algorithm.Groebner

open LinearAlgebra OrderedPolynomialCoordinates
open scoped MonomialOrder

variable {n d M : ℕ}

def StandardTail (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (f : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ α ∈ f.support, α ≠ m.degree f → ¬ initialExponent m I α

def MinimalInitialExponent (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (α : Fin n →₀ ℕ) : Prop := Minimal (initialExponent m I) α

/-- The intrinsic reduced Gröbner polynomials of the full ideal. -/
def reducedGroebnerSet (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ)) :
    Set (MvPolynomial (Fin n) ℚ) :=
  {f | f ∈ I ∧ f ≠ 0 ∧ m.Monic f ∧ MinimalInitialExponent m I (m.degree f) ∧ StandardTail m I f}

theorem standardTail_iff (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (f : MvPolynomial (Fin n) ℚ) : StandardTail m I f ↔
      ∀ α ∈ f.support, α ≠ m.degree f → MvPolynomial.monomial α (1 : ℚ) ∉ initialIdeal m I := by
  simp only [StandardTail, monomial_mem_initialIdeal_iff]

theorem eq_of_monic_standardTail (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    {f g : MvPolynomial (Fin n) ℚ} (hf : f ∈ I) (hg : g ∈ I)
    (hfm : m.Monic f) (hgm : m.Monic g) (hdeg : m.degree f = m.degree g)
    (hft : StandardTail m I f) (hgt : StandardTail m I g) : f = g := by
  by_contra hne
  have hsub : f-g ≠ 0 := sub_ne_zero.mpr hne
  let α := m.degree (f-g)
  have hin : initialExponent m I α := ⟨f-g, I.sub_mem hf hg, hsub, le_rfl⟩
  have hnz : (f-g).coeff α ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hsub
  by_cases heq : α = m.degree f
  · rw [MvPolynomial.coeff_sub, heq] at hnz
    have hf1 : f.coeff (m.degree f) = 1 := hfm
    have hg1 : g.coeff (m.degree f) = 1 := by rw [hdeg]; exact hgm
    exact hnz (by rw [hf1,hg1,sub_self])
  · have hfz : f.coeff α = 0 := by
      by_contra h
      exact hft α (MvPolynomial.mem_support_iff.mpr h) heq hin
    have hgz : g.coeff α = 0 := by
      by_contra h
      exact hgt α (MvPolynomial.mem_support_iff.mpr h) (by simpa only [← hdeg] using heq) hin
    exact hnz (by rw [MvPolynomial.coeff_sub,hfz,hgz,sub_self])

theorem reducedGroebnerSet_degree_injective (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) : Set.InjOn m.degree (reducedGroebnerSet m I) := by
  intro f hf g hg h
  exact eq_of_monic_standardTail m I hf.1 hg.1 hf.2.2.1 hg.2.2.1 h hf.2.2.2.2 hg.2.2.2.2

theorem exponentDegree_mono {α β : Fin n →₀ ℕ} (h : α ≤ β) : α.degree ≤ β.degree := by
  simp only [Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem minimalInitialExponents_finite (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) : {α | MinimalInitialExponent m I α}.Finite := by
  apply IsAntichain.finite_of_partiallyWellOrderedOn ?_ (Finsupp.isPWO _)
  intro α hα β hβ hne hle
  exact hne (le_antisymm hle (hβ.2 hα.1 hle))

theorem exists_minimal_initial_le (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) {α : Fin n →₀ ℕ} (hα : initialExponent m I α) :
    ∃ β ≤ α, MinimalInitialExponent m I β :=
  exists_minimal_le_of_wellFoundedLT (initialExponent m I) α hα

theorem reducedGroebnerSet_finite (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) : (reducedGroebnerSet m I).Finite := by
  apply Set.Finite.of_finite_image (f := m.degree)
  · exact (minimalInitialExponents_finite m I).subset (by rintro _ ⟨f,hf,rfl⟩; exact hf.2.2.2.1)
  · exact reducedGroebnerSet_degree_injective m I

theorem reduced_row_mem_ideal (_m : MonomialOrder (Fin n))
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M))
    (hspan : (pivotSpan bs).map (polynomialMap e) = truncatedIdealSpace I d)
    (b : PivotRow M) (hb : b ∈ bs) : polynomialMap e b.row ∈ I := by
  have h : polynomialMap e b.row ∈ (pivotSpan bs).map (polynomialMap e) :=
    ⟨b.row, row_mem_rowSpan (List.mem_map.mpr ⟨b,hb,rfl⟩), rfl⟩
  rw [hspan] at h
  exact h.1

theorem reduced_row_standardTail (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Reduced bs)
    (hspan : (pivotSpan bs).map (polynomialMap e) = truncatedIdealSpace I d)
    (b : PivotRow M) (hb : b ∈ bs) : StandardTail m I (polynomialMap e b.row) := by
  intro α hα hne hin
  let a : BoundedMonomial (Fin n) d := ⟨α, (MvPolynomial.le_totalDegree hα).trans (degree_polynomialMap e b.row)⟩
  obtain ⟨c,hc,hca⟩ := (pivots_iff_initial m hdegree e horder I bs hbs.1 hspan a).mpr
    ((monomial_mem_initialIdeal_iff m I α).mpr hin)
  change (e c.pivot).val = α at hca
  have hneq : b.pivot ≠ c.pivot := by
    intro h
    apply hne
    rw [leading_degree_pivot m e horder, h, hca]
  have hz := hbs.2 b hb c hc
  rw [if_neg hneq] at hz
  have hcα : (polynomialMap e b.row).coeff α = 0 := by
    rw [← hca, coeff_polynomialMap, hz]
  exact (MvPolynomial.mem_support_iff.mp hα) hcα

/-- The finite divisibility test performed on the pivot monomials. -/
def KeepPivot (e : Fin M ≃ BoundedMonomial (Fin n) d) (bs : List (PivotRow M))
    (b : PivotRow M) : Prop :=
  ∀ c ∈ bs, (e c.pivot).val ≤ (e b.pivot).val → b.pivot = c.pivot

theorem keepPivot_iff_minimal (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Echelon bs)
    (hspan : (pivotSpan bs).map (polynomialMap e) = truncatedIdealSpace I d)
    (b : PivotRow M) (hb : b ∈ bs) :
    KeepPivot e bs b ↔ MinimalInitialExponent m I (e b.pivot).val := by
  have hp := (monomial_mem_initialIdeal_iff m I _).mp
    ((pivots_iff_initial m hdegree e horder I bs hbs hspan (e b.pivot)).mp ⟨b,hb,rfl⟩)
  constructor
  · intro hkeep
    refine ⟨hp,?_⟩
    intro α hα hle
    let a : BoundedMonomial (Fin n) d := ⟨α, (exponentDegree_mono hle).trans (e b.pivot).property⟩
    obtain ⟨c,hc,hca⟩ := (pivots_iff_initial m hdegree e horder I bs hbs hspan a).mpr
      ((monomial_mem_initialIdeal_iff m I α).mpr hα)
    have heq := hkeep c hc (by simpa only [hca] using hle)
    rw [heq,hca]
  · intro hmin c hc hle
    have hcp := (monomial_mem_initialIdeal_iff m I _).mp
      ((pivots_iff_initial m hdegree e horder I bs hbs hspan (e c.pivot)).mp ⟨c,hc,rfl⟩)
    exact e.injective (Subtype.ext (le_antisymm (hmin.2 hcp hle) hle))

theorem retained_rows_exactly_reduced_truncation (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ, (m.degree f).degree = f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Reduced bs)
    (hspan : (pivotSpan bs).map (polynomialMap e) = truncatedIdealSpace I d)
    (f : MvPolynomial (Fin n) ℚ) :
    (∃ b ∈ bs, KeepPivot e bs b ∧ polynomialMap e b.row = f) ↔
      f ∈ reducedGroebnerSet m I ∧ f.totalDegree ≤ d := by
  constructor
  · rintro ⟨b,hb,hkeep,rfl⟩
    refine ⟨⟨reduced_row_mem_ideal m e I bs hspan b hb, polynomialMap_ne_zero e _ b.ne_zero,
      pivot_monic m e horder b, ?_, reduced_row_standardTail m hdegree e horder I bs hbs hspan b hb⟩,
      degree_polynomialMap e b.row⟩
    rw [leading_degree_pivot m e horder]
    exact (keepPivot_iff_minimal m hdegree e horder I bs hbs.1 hspan b hb).mp hkeep
  · rintro ⟨hf,hdeg⟩
    let a : BoundedMonomial (Fin n) d := ⟨m.degree f, by change (m.degree f).degree ≤ d; rw [hdegree]; exact hdeg⟩
    obtain ⟨b,hb,hba⟩ := (pivots_iff_initial m hdegree e horder I bs hbs.1 hspan a).mpr
      ((monomial_mem_initialIdeal_iff m I _).mpr ⟨f,hf.1,hf.2.1,le_rfl⟩)
    have hl : m.degree (polynomialMap e b.row) = m.degree f := (leading_degree_pivot m e horder b).trans hba
    refine ⟨b,hb,?_,eq_of_monic_standardTail m I
      (reduced_row_mem_ideal m e I bs hspan b hb) hf.1 (pivot_monic m e horder b) hf.2.2.1 hl
      (reduced_row_standardTail m hdegree e horder I bs hbs hspan b hb) hf.2.2.2.2⟩
    apply (keepPivot_iff_minimal m hdegree e horder I bs hbs.1 hspan b hb).mpr
    simpa only [hba] using hf.2.2.2.1

end ImpDichotomy.Algorithm.Groebner

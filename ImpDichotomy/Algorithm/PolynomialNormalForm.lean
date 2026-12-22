import ImpDichotomy.LinearAlgebra.RowNormalForm
import ImpDichotomy.Algorithm.ReducedGroebnerBasis

/-! # Standard polynomial normal forms from the full truncated ideal space

Reduced rows for the entire degree-bounded ideal space, including all its
nonminimal leading monomials, give a normal form by simultaneous pivot
subtraction.  The resulting standard representative is unique modulo the
full original ideal, even among representatives with no degree bound.
-/

namespace ImpDichotomy.Algorithm.Groebner

open LinearAlgebra OrderedPolynomialCoordinates
open scoped MonomialOrder

variable {n d M : ℕ}

def StandardPolynomial (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (r : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ α∈r.support,¬initialExponent m I α

def IsStandardNormalForm (m : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (f r : MvPolynomial (Fin n) ℚ) : Prop :=
  f-r∈I ∧ StandardPolynomial m I r

theorem standardPolynomial_zero (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) : StandardPolynomial m I 0 := by
  simp [StandardPolynomial]

theorem StandardPolynomial.sub {m : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℚ)} {r s : MvPolynomial (Fin n) ℚ}
    (hr : StandardPolynomial m I r) (hs : StandardPolynomial m I s) :
    StandardPolynomial m I (r-s) := by
  intro α hα
  rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin n) r s hα) with h | h
  · exact hr α h
  · exact hs α h

theorem standard_normal_form_unique (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (f r s : MvPolynomial (Fin n) ℚ)
    (hr : IsStandardNormalForm m I f r) (hs : IsStandardNormalForm m I f s) : r=s := by
  have hmem : r-s∈I := by
    have h := I.sub_mem hs.1 hr.1
    convert h using 1
    abel
  exact sub_eq_zero.mp (no_nonzero_standard_ideal_element m I hmem (hr.2.sub hs.2))

theorem IsStandardNormalForm.mem_ideal_iff_zero
    {m : MonomialOrder (Fin n)} {I : Ideal (MvPolynomial (Fin n) ℚ)}
    {f r : MvPolynomial (Fin n) ℚ} (h : IsStandardNormalForm m I f r) :
    f∈I ↔ r=0 := by
  constructor
  · intro hf
    exact standard_normal_form_unique m I f r 0 h
      ⟨by simpa only [sub_zero] using hf,standardPolynomial_zero m I⟩
  · intro hr
    simpa only [hr,sub_zero] using h.1

theorem polynomial_rowNormalForm_standard (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ,(m.degree f).degree=f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Reduced bs)
    (hspan : (pivotSpan bs).map (polynomialMap e)=truncatedIdealSpace I d)
    (q : Row M) : StandardPolynomial m I (polynomialMap e (rowNormalForm bs q)) := by
  intro α hα hinitial
  let a : BoundedMonomial (Fin n) d :=
    ⟨α,(MvPolynomial.le_totalDegree hα).trans (degree_polynomialMap e _)⟩
  obtain ⟨b,hb,hba⟩ := (pivots_iff_initial m hdegree e horder I bs hbs.1 hspan a).mpr
    ((monomial_mem_initialIdeal_iff m I α).mpr hinitial)
  change (e b.pivot).val=α at hba
  have hcoeff : (polynomialMap e (rowNormalForm bs q)).coeff α=0 := by
    rw [← hba,coeff_polynomialMap,rowNormalForm_at_pivot bs hbs q b hb]
  exact (MvPolynomial.mem_support_iff.mp hα) hcoeff

theorem polynomial_rowNormalForm_spec (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ,(m.degree f).degree=f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Reduced bs)
    (hspan : (pivotSpan bs).map (polynomialMap e)=truncatedIdealSpace I d)
    (q : Row M) :
    (polynomialMap e (rowNormalForm bs q)).totalDegree≤d ∧
      IsStandardNormalForm m I (polynomialMap e q) (polynomialMap e (rowNormalForm bs q)) ∧
      ∀ s : MvPolynomial (Fin n) ℚ,
        polynomialMap e q-s∈I → StandardPolynomial m I s →
          s=polynomialMap e (rowNormalForm bs q) := by
  have hmem : polynomialMap e q-polynomialMap e (rowNormalForm bs q)∈I := by
    have h : polynomialMap e (q-rowNormalForm bs q)∈truncatedIdealSpace I d := by
      rw [← hspan]
      exact ⟨_,sub_rowNormalForm_mem_span bs q,rfl⟩
    simpa only [map_sub] using h.1
  have hstandard := polynomial_rowNormalForm_standard m hdegree e horder I bs hbs hspan q
  refine ⟨degree_polynomialMap e _,⟨hmem,hstandard⟩,?_⟩
  intro s hs hstd
  exact standard_normal_form_unique m I (polynomialMap e q) s _ ⟨hs,hstd⟩ ⟨hmem,hstandard⟩

theorem polynomial_rowNormalForm_spec_of_eq (m : MonomialOrder (Fin n))
    (hdegree : ∀ f : MvPolynomial (Fin n) ℚ,(m.degree f).degree=f.totalDegree)
    (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (horder : StrictAnti (fun i : Fin M => m.toSyn (e i).val))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (bs : List (PivotRow M)) (hbs : Reduced bs)
    (hspan : (pivotSpan bs).map (polynomialMap e)=truncatedIdealSpace I d)
    (q : Row M) (f : MvPolynomial (Fin n) ℚ) (hq : polynomialMap e q=f) :
    (polynomialMap e (rowNormalForm bs q)).totalDegree≤d ∧
      f-polynomialMap e (rowNormalForm bs q)∈I ∧
      (∀ α∈(polynomialMap e (rowNormalForm bs q)).support,¬initialExponent m I α) ∧
      ∀ s : MvPolynomial (Fin n) ℚ,
        f-s∈I → (∀ α∈s.support,¬initialExponent m I α) →
          s=polynomialMap e (rowNormalForm bs q) := by
  obtain ⟨hdeg,hspec,hunique⟩ := polynomial_rowNormalForm_spec m hdegree e horder I bs hbs hspan q
  rw [hq] at hspec hunique
  exact ⟨hdeg,hspec.1,hspec.2,hunique⟩

theorem grlex_rowNormalForm_spec (I : Ideal (MvPolynomial (Fin n) ℚ))
    (bs : List (PivotRow (orderedMonomials (MonomialOrder.degLex (σ:=Fin n)) d).length))
    (hbs : Reduced bs)
    (hspan : (pivotSpan bs).map (polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d))=
      truncatedIdealSpace I d)
    (q : Row (orderedMonomials (MonomialOrder.degLex (σ:=Fin n)) d).length)
    (f : MvPolynomial (Fin n) ℚ)
    (hq : polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d) q=f) :
    (polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d) (rowNormalForm bs q)).totalDegree≤d ∧
      f-polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d) (rowNormalForm bs q)∈I ∧
      StandardPolynomial MonomialOrder.degLex I
        (polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d) (rowNormalForm bs q)) ∧
      ∀ s : MvPolynomial (Fin n) ℚ,
        f-s∈I → StandardPolynomial MonomialOrder.degLex I s →
          s=polynomialMap (orderedMonomialEquiv MonomialOrder.degLex d) (rowNormalForm bs q) :=
  polynomial_rowNormalForm_spec_of_eq _ (fun _ => MvPolynomial.degree_degLexDegree)
    _ (orderedMonomialEquiv_strictAnti _ _) I bs hbs hspan q f hq

end ImpDichotomy.Algorithm.Groebner

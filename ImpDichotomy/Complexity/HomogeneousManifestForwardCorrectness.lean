import ImpDichotomy.Complexity.HomogeneousManifestForwardVectors
import ImpDichotomy.Complexity.HomogeneousInverseReduction
import ImpDichotomy.Complexity.MachineSparseCoefficients

/-! # The forward manifest expands to the original sparse polynomial exactly -/

namespace ImpDichotomy.Complexity.HomogeneousManifestForwardCorrectness

open Algorithm Reduction.Homogeneous HomogeneousCircuitMachine
open HomogeneousExpansionMachine HomogeneousManifestForwardVectors HomogeneousManifestAccumulator

variable {D : Type} {Γ : Language D} {d : ℕ}

private theorem sumValues_apply {w : ℕ} (value : TermData → Fin w → ℚ) (terms : List TermData) (j : Fin w) :
    sumValues value terms j=(terms.map (fun t => t.1.value*value t j)).sum := by
  induction terms with
  | nil => rfl
  | cons t terms ih => simpa only [sumValues,List.map_cons,List.sum_cons,Pi.add_apply] using congrArg (fun x => t.1.value*value t j+x) ih

theorem wordVector_contribution (n d : ℕ) (t : TermData) (j : Fin (finiteMonomials n d).length) :
    t.1.value*wordVector n d t.2 j=
      (SparseCoefficientMachine.contribution (t,monomialData ((finiteMonomialIndex n d).symm j))).value := by
  have he : MonomialOrderMachine.equalExponents (monomialData ((finiteMonomialIndex n d).symm j),t.2)=
      MonomialOrderMachine.equalExponents (t.2,monomialData ((finiteMonomialIndex n d).symm j)) :=
    Bool.eq_iff_iff.mpr (HomogeneousCircuitInputMachine.equalExponents_swap _ _)
  unfold wordVector SparseCoefficientMachine.contribution
  rw [he]
  split <;> simp only [RationalCoefficient.value_rawZero,mul_zero,mul_one]

noncomputable def coefficientRow (q : Input Γ d) : LinearAlgebra.Row (finiteMonomials q.declarations.length d).length :=
  fun j => q.polynomial.toMvPolynomial.coeff ((finiteMonomialIndex q.declarations.length d).symm j).val

theorem sumValues_erased (q : Input Γ d) :
    sumValues (fun t : TermData => wordVector q.declarations.length d t.2)
      (q.polynomial.terms.map BinaryInput.Unbounded.eraseTerm)=coefficientRow q := by
  funext j
  rw [sumValues_apply]
  let a := (finiteMonomialIndex q.declarations.length d).symm j
  have he:=congrArg RationalCoefficient.value (SparseCoefficientMachine.entry_erased q.polynomial a)
  simp only [SparseCoefficientMachine.entry,NormalizedFractionMachine.value_normalize,MatrixVectorMachine.value_sumValues,
    List.map_map,Function.comp_def,RationalCoefficient.value_ofRat] at he
  calc
    _=(q.polynomial.terms.map (fun t =>
      (SparseCoefficientMachine.contribution (BinaryInput.Unbounded.eraseTerm t,monomialData a)).value)).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      exact wordVector_contribution q.declarations.length d (BinaryInput.Unbounded.eraseTerm t) j
    _=q.polynomial.toMvPolynomial.coeff a.val := he
    _=coefficientRow q j := rfl

theorem vector_write_erased (q : Input Γ d) :
    vector d (HomogeneousManifestForwardMachine.write (BinaryInput.Unbounded.eraseInput q))=
      RationalRowMachine.canonicalRow (coefficientRow q) := by
  rw [vector_write]
  apply congrArg RationalRowMachine.canonicalRow
  exact sumValues_erased q

noncomputable def decoded (q : Input Γ d) : Input Γ d :=
  ⟨q.declarations,q.constraints,coefficientQuery (coefficientRow q)⟩

theorem decoded_polynomial (q : Input Γ d) : (decoded q).polynomial.toMvPolynomial=q.polynomial.toMvPolynomial := by
  obtain ⟨r,hr⟩:=coefficientPolynomialMap_surjective_bounded q.polynomial.toMvPolynomial q.polynomial.totalDegree_toMvPolynomial_le
  have he : coefficientRow q=r := by
    funext j
    unfold coefficientRow
    rw [←hr,coefficientPolynomialMap_coeff,Equiv.apply_symm_apply]
  change (coefficientQuery (coefficientRow q)).toMvPolynomial=_
  rw [←coefficientPolynomialMap_eq_query,he,hr]

@[simp] theorem decoded_instance (q : Input Γ d) : (decoded q).instance=q.instance := rfl

theorem expansion_write (q : Input Γ d) :
    HomogeneousExpansionMachine.write d (HomogeneousManifestForwardMachine.write (BinaryInput.Unbounded.eraseInput q))=
      BinaryInput.Unbounded.eraseInput (decoded q) := by
  change (q.declarations,(q.constraints.map BinaryInput.Unbounded.eraseConstraint,
    CoefficientPolynomialMachine.terms d (q.declarations,
      vector d (HomogeneousManifestForwardMachine.write (BinaryInput.Unbounded.eraseInput q)))))=_
  rw [vector_write_erased,terms_canonical_declarations]
  rfl

theorem expansion_binary (q : Input Γ d) :
    HomogeneousExpansionMachine.binary d (HomogeneousManifestForwardMachine.write (BinaryInput.Unbounded.eraseInput q))=
      (BinaryInput.inputCodec Γ d).encode (decoded q) := by
  rw [HomogeneousExpansionMachine.binary,expansion_write,←BinaryInput.Unbounded.input_encode_erase]

theorem canonical_correct [Fintype D] (label : D → ℚ) (hinj : Function.Injective label) (q : Input Γ d) :
    HomogeneousManifestForwardMachine.binary (BinaryInput.Unbounded.eraseInput q)∈HomogeneousInverseReduction.language Γ d label ↔
      q.polynomial.toMvPolynomial∉q.instance.vanishingIdeal label := by
  rw [HomogeneousManifestForwardMachine.binary,HomogeneousInverseReduction.encode_mem_language Γ d label _
    (HomogeneousManifestForwardMachine.valid_eraseInput Γ d q)]
  rw [←HomogeneousManifestSemantics.binary_correct label hinj _,expansion_binary,
    BinaryInput.encode_mem_nonmembershipLanguage,decoded_instance,decoded_polynomial]

end ImpDichotomy.Complexity.HomogeneousManifestForwardCorrectness

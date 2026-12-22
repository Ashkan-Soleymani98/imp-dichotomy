import ImpDichotomy.Complexity.MachineHomogeneousManifestValidation
import ImpDichotomy.Complexity.HomogeneousCircuitInputCorrectness
import ImpDichotomy.Reduction.Homogeneous.MonomialPresentation

/-!
# Every valid raw monomial word has an actual fixed-table presentation

Repeated variables in a word are collected into positive exponents on a
distinct scope. The finite table palette and the actual coefficient-vector
initializer therefore cover every validated word, irrespective of its
order or repetitions. The table witness is semantic finite preprocessing;
the scanner's polynomial-time machine is already independently checked.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestMonomials

open Algorithm Reduction.Homogeneous HomogeneousManifestValidationMachine

variable {n d : ℕ}

def factors (word : List ℕ) (h : LeafValid n d word) : List (Fin n) :=
  word.attach.map (fun x => ⟨x.val,h.2.2 x.val x.property⟩)

theorem factors_word (word : List ℕ) (h : LeafValid n d word) :
    (factors word h).map Fin.val=word := by
  simp only [factors,List.map_map,Function.comp_def,List.attach_map_subtype_val]

theorem factors_length (word : List ℕ) (h : LeafValid n d word) :
    (factors word h).length=word.length := by
  simp only [factors,List.length_map,List.length_attach]

def term (word : List ℕ) (h : LeafValid n d word) : Term (Fin n) d where
  coefficient := RationalCoefficient.ofRat 1
  factors := factors word h
  degree_le := (factors_length word h).le.trans h.2.1

theorem term_word (word : List ℕ) (h : LeafValid n d word) :
    (term word h).factors.map Fin.val=word := factors_word word h

def exponents (word : List ℕ) (h : LeafValid n d word) : Fin n →₀ ℕ :=
  (factors word h : Multiset (Fin n)).toFinsupp

theorem exponents_degree_eq (word : List ℕ) (h : LeafValid n d word) :
    (exponents word h).sum (fun _ k => k)=word.length := by
  simpa only [exponents,Multiset.coe_card,factors_length] using
    Multiset.toFinsupp_sum_eq (factors word h : Multiset (Fin n))

theorem exponents_degree (word : List ℕ) (h : LeafValid n d word) :
    (exponents word h).sum (fun _ k => k)≤d :=
  (exponents_degree_eq word h).le.trans h.2.1

theorem exponents_ne_zero (word : List ℕ) (h : LeafValid n d word) :
    exponents word h≠0 := by
  intro hz
  have hh:=exponents_degree_eq word h
  rw [hz] at hh
  simp only [Finsupp.sum_zero_index] at hh
  exact h.1 (List.length_eq_zero_iff.mp hh.symm)

theorem exists_monomial (word : List ℕ) (h : LeafValid n d word) :
    ∃ m : MonomialInput (Fin n) d,m.exponents=exponents word h ∧
      HomogeneousCircuitInputMachine.vector
        (word,MonomialCodeMachine.codes d (List.replicate n ()))=
        RationalRowMachine.canonicalRow (CoefficientVectors.unit m.boundedExponent) := by
  obtain ⟨m,hm⟩:=exists_monomialInput (exponents word h)
    (exponents_ne_zero word h) (exponents_degree word h)
  have he : m.exponents=exponents word h :=
    MvPolynomial.monomial_left_injective (by norm_num : (1 : ℚ)≠0)
      (m.polynomial_eq_monomial.symm.trans hm)
  refine ⟨m,he,?_⟩
  rw [←term_word word h]
  exact HomogeneousCircuitInputMachine.vector_of_term (term word h) m.boundedExponent he.symm

noncomputable def monomial (word : List ℕ) (h : LeafValid n d word) : MonomialInput (Fin n) d :=
  Classical.choose (exists_monomial word h)

theorem monomial_exponents (word : List ℕ) (h : LeafValid n d word) :
    (monomial word h).exponents=exponents word h :=
  (Classical.choose_spec (exists_monomial word h)).1

theorem monomial_vector (word : List ℕ) (h : LeafValid n d word) :
    HomogeneousCircuitInputMachine.vector
      (word,MonomialCodeMachine.codes d (List.replicate n ()))=
      RationalRowMachine.canonicalRow (CoefficientVectors.unit (monomial word h).boundedExponent) :=
  (Classical.choose_spec (exists_monomial word h)).2

theorem monomial_polynomial (word : List ℕ) (h : LeafValid n d word) :
    (monomial word h).polynomial=(term word h).toMvPolynomial := by
  rw [MonomialInput.polynomial_eq_monomial,monomial_exponents]
  simp only [term,Term.toMvPolynomial,RationalCoefficient.value_ofRat,MvPolynomial.C_1,one_mul]
  exact (monomialPolynomial_eq_monomial _).symm

noncomputable def family (words : List (List ℕ))
    (h : ∀ word∈words,LeafValid n d word) (i : Fin words.length) : MonomialInput (Fin n) d :=
  monomial (words.get i) (h (words.get i) (List.get_mem _ i))

theorem family_vector (words : List (List ℕ))
    (h : ∀ word∈words,LeafValid n d word) (i : Fin words.length) :
    HomogeneousCircuitInputMachine.vector
      (words.get i,MonomialCodeMachine.codes d (List.replicate n ()))=
      RationalRowMachine.canonicalRow (CoefficientVectors.unit (family words h i).boundedExponent) :=
  monomial_vector (words.get i) (h (words.get i) (List.get_mem _ i))

theorem initial_family (words : List (List ℕ)) (h : ∀ word∈words,LeafValid n d word) :
    HomogeneousCircuitInputMachine.initial
      (words,MonomialCodeMachine.codes d (List.replicate n ()))=
      HomogeneousCircuitMachine.canonicalRows (HomogeneousCircuitMachine.inputAt
        (Sum.elim (fun _ : Unit => CoefficientVectors.unit (CoefficientVectors.constantIndex n d))
          (fun i => CoefficientVectors.unit (family words h i).boundedExponent))) := by
  simp only [HomogeneousCircuitInputMachine.initial,HomogeneousCircuitInputMachine.vector_constant,
    HomogeneousCircuitMachine.canonicalRows_inputAt,Sum.elim_inl,Sum.elim_inr]
  apply congrArg (List.cons (RationalRowMachine.canonicalRow
    (CoefficientVectors.unit (CoefficientVectors.constantIndex n d))))
  conv_lhs => rw [←List.ofFn_get words,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact family_vector words h i

end ImpDichotomy.Complexity.HomogeneousManifestMonomials

import ImpDichotomy.Complexity.MachineHomogeneousCircuitInputs
import ImpDichotomy.Complexity.HomogeneousCircuitRelabel
import ImpDichotomy.Complexity.MachineSparseCoefficients
import ImpDichotomy.Reduction.Homogeneous.MonomialInputWords

/-!
# Exact coefficient rows emitted by the homogeneous circuit initializer

The actual finite monomial-word catalogue has precisely the order of
`finiteMonomialIndex`. Comparing multiplicities with a displayed table's
literal factor word therefore emits its canonical coefficient unit row.
This includes the empty word for the constant input, without a positive
degree or nonempty variable-carrier assumption.
-/

namespace ImpDichotomy.Complexity.HomogeneousCircuitInputMachine

open Algorithm Reduction.Homogeneous

theorem equalExponents_swap (xs ys : Word) :
    MonomialOrderMachine.equalExponents (xs,ys)=true ↔
      MonomialOrderMachine.equalExponents (ys,xs)=true := by
  rw [MonomialOrderMachine.equalExponents_eq_true,MonomialOrderMachine.equalExponents_eq_true]
  exact ⟨fun h i => (h i).symm,fun h i => (h i).symm⟩

theorem coefficient_of_term {n d k : ℕ} (t : Term (Fin n) k)
    (α a : BoundedMonomial (Fin n) d)
    (ht : (t.factors : Multiset (Fin n)).toFinsupp=α.val) :
    coefficient (monomialData a,t.factors.map Fin.val)=
      RationalCoefficient.ofRat (if a=α then 1 else 0) := by
  have he : MonomialOrderMachine.equalExponents (monomialData a,t.factors.map Fin.val)=true ↔ a=α := by
    rw [equalExponents_swap,SparseCoefficientMachine.factors_equalExponents,ht]
    exact ⟨fun h => Subtype.ext h.symm,fun h => congrArg Subtype.val h.symm⟩
  by_cases h : a=α
  · unfold coefficient
    rw [if_pos (he.mpr h),if_pos h]
    rfl
  · unfold coefficient
    rw [if_neg (fun hh => h (he.mp hh)),if_neg h]
    rfl

theorem vector_of_term {n d k : ℕ} (t : Term (Fin n) k)
    (α : BoundedMonomial (Fin n) d)
    (ht : (t.factors : Multiset (Fin n)).toFinsupp=α.val) :
    vector (t.factors.map Fin.val,MonomialCodeMachine.codes d (List.replicate n ()))=
      RationalRowMachine.canonicalRow (CoefficientVectors.unit α) := by
  rw [vector,MonomialCodeMachine.codes_replicate,List.map_map]
  change (finiteMonomials n d).map (fun a => coefficient (monomialData a,t.factors.map Fin.val))=
    List.ofFn (fun i => RationalCoefficient.ofRat (CoefficientVectors.unit α i))
  conv_lhs => rw [←List.ofFn_get (finiteMonomials n d),List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [coefficient_of_term t α _ ht]
  have he : (finiteMonomials n d).get i=α ↔ i=finiteMonomialIndex n d α := by
    change (finiteMonomialIndex n d).symm i=α ↔ i=finiteMonomialIndex n d α
    exact ⟨fun h => by simpa using congrArg (finiteMonomialIndex n d) h,
      fun h => by rw [h,Equiv.symm_apply_apply]⟩
  simp only [CoefficientVectors.unit]
  congr 1
  exact if_congr he rfl rfl

theorem vector_monomial {n d : ℕ} (m : MonomialInput (Fin n) d) :
    vector (m.factorWord,MonomialCodeMachine.codes d (List.replicate n ()))=
      RationalRowMachine.canonicalRow (CoefficientVectors.unit m.boundedExponent) := by
  rw [←m.factorTerm_word]
  exact vector_of_term m.factorTerm m.boundedExponent m.factorTerm_exponents

theorem vector_constant (n d : ℕ) :
    vector ([],MonomialCodeMachine.codes d (List.replicate n ()))=
      RationalRowMachine.canonicalRow (CoefficientVectors.unit (CoefficientVectors.constantIndex n d)) := by
  let t : Term (Fin n) 0 := ⟨RationalCoefficient.ofRat 1,[],by simp⟩
  exact vector_of_term t (CoefficientVectors.constantIndex n d) (by simp [t,CoefficientVectors.constantIndex])

theorem initial_query {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    initial (List.ofFn (fun i => (Q.monomials i).factorWord),
      MonomialCodeMachine.codes d (List.replicate n ()))=
      HomogeneousCircuitMachine.canonicalRows
        (HomogeneousCircuitMachine.inputAt Q.inputCoefficientVectors) := by
  simp only [initial,List.map_ofFn,vector_constant,HomogeneousCircuitMachine.canonicalRows_inputAt,
    CircuitQuery.inputCoefficientVectors,Sum.elim_inl,Sum.elim_inr]
  apply congrArg (List.cons (RationalRowMachine.canonicalRow
    (CoefficientVectors.unit (CoefficientVectors.constantIndex n d))))
  apply congrArg List.ofFn
  funext i
  exact vector_monomial (Q.monomials i)

end ImpDichotomy.Complexity.HomogeneousCircuitInputMachine

import ImpDichotomy.Complexity.HomogeneousMonomialCorrectness
import ImpDichotomy.Reduction.Homogeneous.PolynomialCircuitPresentation

/-! # The exact restricted query underlying the executable term-order writer

Nonconstant source-term positions index the displayed monomial tables.
Duplicate monomials retain separate table outputs. Reversing the abstract
linear-combination term list makes its backwards recursion append gates in
the executable writer's original source order.
-/

namespace ImpDichotomy.Complexity.HomogeneousSourceQuery

open Reduction.Homogeneous
noncomputable section

variable {D : Type} {Γ : Language D} {d : ℕ}

def factors (q : Input Γ d) (i : Fin q.polynomial.terms.length) : List ℕ :=
  (q.polynomial.terms.get i).factors.map Fin.val

theorem factors_degree (q : Input Γ d) (i : Fin q.polynomial.terms.length) : (factors q i).length≤d := by
  simpa only [factors,List.length_map] using (q.polynomial.terms.get i).degree_le

def Nonconstant (q : Input Γ d) := {i : Fin q.polynomial.terms.length // factors q i≠[]}
instance (q : Input Γ d) : Fintype (Nonconstant q) := by
  classical
  unfold Nonconstant
  infer_instance

def shape (q : Input Γ d) (i : Nonconstant q) :=
  HomogeneousMonomialMachine.factorShape d (factors q i.val) i.property (factors_degree q i.val)

theorem factor_bound (q : Input Γ d) (i : Fin q.polynomial.terms.length) (x : ℕ)
    (hx : x∈FiniteSupportMachine.normalize (factors q i)) : x<q.declarations.length := by
  have hm:=(HomogeneousMonomialMachine.normalized_mem (factors q i) x).mp hx
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hm
  exact j.isLt

def scope (q : Input Γ d) (i : Nonconstant q) : Fin (shape q i).arity → Fin q.declarations.length := by
  change Fin (FiniteSupportMachine.normalize (factors q i.val)).length → Fin q.declarations.length
  exact fun j => ⟨(FiniteSupportMachine.normalize (factors q i.val)).get j,
    factor_bound q i.val _ (List.get_mem _ j)⟩

def monomialInput (q : Input Γ d) (i : Nonconstant q) : MonomialInput (Fin q.declarations.length) d where
  shape := shape q i
  scope := scope q i
  distinct := by
    intro a b h
    apply HomogeneousMonomialMachine.factorScope_injective (factors q i.val)
    exact congrArg Fin.val h

def natValues {n : ℕ} (a : Fin n → ℚ) (x : ℕ) : ℚ := if hx : x<n then a ⟨x,hx⟩ else 0

theorem natValues_fin {n : ℕ} (a : Fin n → ℚ) (x : Fin n) : natValues a x.val=a x := by
  simp only [natValues,dif_pos x.isLt]

theorem factors_value (q : Input Γ d) (i : Fin q.polynomial.terms.length) (a : Fin q.declarations.length → ℚ) :
    ((factors q i).map (natValues a)).prod=monomialValue a (q.polynomial.terms.get i).factors := by
  rw [Algorithm.monomialValue_eq_prod]
  congr 1
  simp only [factors,List.map_map,Function.comp_def,natValues_fin]

theorem monomialInput_value (q : Input Γ d) (i : Nonconstant q) (a : Fin q.declarations.length → ℚ) :
    (monomialInput q i).shape.value (a ∘ (monomialInput q i).scope)=
      monomialValue a (q.polynomial.terms.get i.val).factors := by
  have he (j : Fin (shape q i).arity) : natValues a ((FiniteSupportMachine.normalize (factors q i.val)).get j)=a (scope q i j) := by
    rw [natValues,dif_pos (factor_bound q i.val _ (List.get_mem _ j))]
    rfl
  calc
    _=(shape q i).value (fun j => natValues a ((FiniteSupportMachine.normalize (factors q i.val)).get j)) := by
      apply congrArg (shape q i).value
      funext j
      exact (he j).symm
    _=((factors q i.val).map (natValues a)).prod :=
      HomogeneousMonomialMachine.factorShape_value d (factors q i.val) i.property (factors_degree q i.val) (natValues a)
    _=_:=factors_value q i.val a

def monomials (q : Input Γ d) : Fin (Fintype.card (Nonconstant q)) → MonomialInput (Fin q.declarations.length) d :=
  fun j => monomialInput q ((Fintype.equivFin (Nonconstant q)).symm j)

def termRef (q : Input Γ d) (i : Fin q.polynomial.terms.length) : Unit ⊕ Fin (Fintype.card (Nonconstant q)) :=
  if hi : factors q i=[] then .inl () else .inr (Fintype.equivFin (Nonconstant q) ⟨i,hi⟩)

def terms (q : Input Γ d) : List (ℚ × (Unit ⊕ Fin (Fintype.card (Nonconstant q)))) :=
  List.ofFn (fun i : Fin q.polynomial.terms.length => ((q.polynomial.terms.get i).coefficient.value,termRef q i))

def query (q : Input Γ d) : CircuitQuery (Fin q.declarations.length) d :=
  linearCombinationQuery (monomials q) (terms q).reverse

theorem input_at_term (q : Input Γ d) (a : Fin q.declarations.length → ℚ) (i : Fin q.polynomial.terms.length) :
    (query q).inputValues a (termRef q i)=monomialValue a (q.polynomial.terms.get i).factors := by
  unfold termRef
  split_ifs with hi
  · have hl:=congrArg List.length hi
    simp only [factors,List.length_map,List.length_nil] at hl
    have hf : (q.polynomial.terms.get i).factors=[]:=List.length_eq_zero.mp hl
    simp only [CircuitQuery.inputValues,Sum.elim_inl,hf,monomialValue]
  · change (monomialInput q ((Fintype.equivFin (Nonconstant q)).symm
      (Fintype.equivFin (Nonconstant q) ⟨i,hi⟩))).shape.value
        (a ∘ (monomialInput q ((Fintype.equivFin (Nonconstant q)).symm
          (Fintype.equivFin (Nonconstant q) ⟨i,hi⟩))).scope)=_
    rw [Equiv.symm_apply_apply]
    exact monomialInput_value q ⟨i,hi⟩ a

theorem eval_query (q : Input Γ d) (a : Fin q.declarations.length → ℚ) :
    MvPolynomial.eval a (query q).polynomial=q.polynomial.value a := by
  rw [CircuitQuery.eval_polynomial]
  change (CircuitProgram.linearCombination (.inl ()) (terms q).reverse).output ((query q).inputValues a)=_
  rw [CircuitProgram.linearCombination_output,List.map_reverse,List.sum_reverse]
  simp only [terms,List.map_ofFn,Function.comp_def,input_at_term,smul_eq_mul,SparsePolynomial.value,Term.value]
  apply congrArg List.sum
  simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map q.polynomial.terms
    (fun t => t.coefficient.value*monomialValue a t.factors)

end
end ImpDichotomy.Complexity.HomogeneousSourceQuery

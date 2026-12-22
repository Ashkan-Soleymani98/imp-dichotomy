import ImpDichotomy.Complexity.MachinePolynomialMultiples
import ImpDichotomy.Algorithm.TruncatedGroebnerSpan

/-! # Exact bounded-multiple semantics, including sparse cancellation -/

namespace ImpDichotomy.Complexity.PolynomialMultiplesMachine

open Algorithm LinearAlgebra MonomialMatrixMachine SparseCoefficientMachine OrderedPolynomialCoordinates

variable {n d k M : ℕ}

theorem termCheck_canonical (c : ℚ) (β α : BoundedMonomial (Fin n) d) :
    termCheck d ((RationalCoefficient.ofRat c,monomialData β),monomialData α)=true ↔
      c≠0 → β.val.degree+α.val.degree≤d := by
  by_cases hc:c=0
  · simp [termCheck,hc,RationalCoefficient.ofRat]
  · have hn := Rat.num_ne_zero.mpr hc
    simp only [termCheck,RationalCoefficient.ofRat,hn,if_pos,decide_eq_true_eq,
      monomialData_length_exact,ne_eq,hc,not_false_eq_true,true_implies]

theorem admissible_erased_iff (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (f : SparsePolynomial (Fin n) k) (α : BoundedMonomial (Fin n) d) :
    admissible d (f.terms.map IndexedPolynomialMachine.prepareTerm,(monomialData α,catalogue e))=true ↔
      ∀ β : BoundedMonomial (Fin n) d, f.toMvPolynomial.coeff β.val≠0 → β.val.degree+α.val.degree≤d := by
  rw [admissible,canonicalTerms,row_erased,polynomial_canonical,List.all_eq_true]
  constructor
  · intro h β
    have hi := h (RationalCoefficient.ofRat (f.toMvPolynomial.coeff β.val),monomialData β)
      (List.mem_ofFn.mpr ⟨e.symm β,by simp [coefficientVector]⟩)
    exact (termCheck_canonical _ β α).mp hi
  · intro h t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact (termCheck_canonical _ (e i) α).mpr (h (e i))

theorem admissible_erased_degree (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (f : SparsePolynomial (Fin n) d) (hne : f.toMvPolynomial≠0) (α : BoundedMonomial (Fin n) d) :
    admissible d (f.terms.map IndexedPolynomialMachine.prepareTerm,(monomialData α,catalogue e))=true ↔
      α.val.degree+f.toMvPolynomial.totalDegree≤d := by
  rw [admissible_erased_iff]
  constructor
  · intro h
    let β : BoundedMonomial (Fin n) d := ⟨MonomialOrder.degLex.degree f.toMvPolynomial,by
      change (MonomialOrder.degLex.degree f.toMvPolynomial).degree≤d
      rw [MvPolynomial.degree_degLexDegree]
      exact SparsePolynomial.totalDegree_toMvPolynomial_le f⟩
    have hc := MonomialOrder.degLex.coeff_degree_ne_zero_iff.mpr hne
    have hb := h β hc
    change (MonomialOrder.degLex.degree f.toMvPolynomial).degree+α.val.degree≤d at hb
    rw [MvPolynomial.degree_degLexDegree] at hb
    omega
  · intro h β hβ
    exact (Nat.add_le_add_right (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hβ)) _).trans
      (by simpa only [Nat.add_comm] using h)

def typedMultiple (f : SparsePolynomial (Fin n) k) (α : BoundedMonomial (Fin n) d) : SparsePolynomial (Fin n) (d+k) :=
  ⟨f.terms.map (fun t =>
    { coefficient := t.coefficient
      factors := α.val.toMultiset.sort (· ≤ ·)++t.factors
      degree_le := by
        rw [List.length_append]
        exact Nat.add_le_add (by simpa only [Multiset.length_sort,Finsupp.card_toMultiset] using α.property) t.degree_le })⟩

theorem typedMultiple_erased (f : SparsePolynomial (Fin n) k) (α : BoundedMonomial (Fin n) d) :
    (typedMultiple f α).terms.map IndexedPolynomialMachine.prepareTerm=
      multiply (f.terms.map IndexedPolynomialMachine.prepareTerm,monomialData α) := by
  simp only [typedMultiple,multiply,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  simp only [IndexedPolynomialMachine.prepareTerm,List.map_append,multiplyTerm,monomialData]

theorem typedMultiple_polynomial (f : SparsePolynomial (Fin n) k) (α : BoundedMonomial (Fin n) d) :
    (typedMultiple f α).toMvPolynomial=MvPolynomial.monomial α.val (1 : ℚ)*f.toMvPolynomial := by
  have hm (xs ys : List (Fin n)) : monomialPolynomial (xs++ys)=monomialPolynomial xs*monomialPolynomial ys := by
    induction xs with
    | nil => simp [monomialPolynomial]
    | cons x xs ih => simp only [List.cons_append,monomialPolynomial,ih,mul_assoc]
  simp only [typedMultiple,SparsePolynomial.toMvPolynomial,List.map_map,Function.comp_def]
  rw [← List.sum_map_mul_left]
  change _ = (f.terms.map (fun t => MvPolynomial.monomial α.val (1 : ℚ)*t.toMvPolynomial)).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change MvPolynomial.C t.coefficient.value * monomialPolynomial (_++t.factors) = _
  rw [hm,monomialPolynomial_eq_monomial,Multiset.sort_eq,Finsupp.toMultiset_toFinsupp,Term.toMvPolynomial]
  ring

def guarded (e : Fin M ≃ BoundedMonomial (Fin n) d) (f : SparsePolynomial (Fin n) d)
    (α : BoundedMonomial (Fin n) d) : SparsePolynomial (Fin n) (d+d) :=
  if admissible d (f.terms.map IndexedPolynomialMachine.prepareTerm,(monomialData α,catalogue e)) then typedMultiple f α else ⟨[]⟩

theorem guarded_erased (e : Fin M ≃ BoundedMonomial (Fin n) d) (f : SparsePolynomial (Fin n) d)
    (α : BoundedMonomial (Fin n) d) :
    (guarded e f α).terms.map IndexedPolynomialMachine.prepareTerm=
      multiple d (f.terms.map IndexedPolynomialMachine.prepareTerm,(monomialData α,catalogue e)) := by
  unfold guarded multiple
  split_ifs <;> simp only [typedMultiple_erased,List.map_nil]

theorem guarded_polynomial (e : Fin M ≃ BoundedMonomial (Fin n) d) (f : SparsePolynomial (Fin n) d)
    (hne : f.toMvPolynomial≠0) (α : BoundedMonomial (Fin n) d) :
    (guarded e f α).toMvPolynomial=
      if α.val.degree+f.toMvPolynomial.totalDegree≤d then MvPolynomial.monomial α.val 1*f.toMvPolynomial else 0 := by
  unfold guarded
  simp only [admissible_erased_degree e f hne α]
  split_ifs
  · exact typedMultiple_polynomial f α
  · rfl

def typedMultiples (e : Fin M ≃ BoundedMonomial (Fin n) d) (fs : List (SparsePolynomial (Fin n) d)) :
    List (SparsePolynomial (Fin n) (d+d)) := fs.flatMap (fun f => List.ofFn (fun i => guarded e f (e i)))

theorem typedMultiples_erased (e : Fin M ≃ BoundedMonomial (Fin n) d) (fs : List (SparsePolynomial (Fin n) d)) :
    (typedMultiples e fs).map (fun f => f.terms.map IndexedPolynomialMachine.prepareTerm)=
      multiples d (fs.map (fun f => f.terms.map IndexedPolynomialMachine.prepareTerm),catalogue e) := by
  simp only [typedMultiples,List.map_flatMap,multiples,List.flatMap_map,Function.comp_def,onePolynomial,catalogue,List.map_ofFn]
  apply congrArg (List.flatMap · fs)
  funext f
  simp only [guarded_erased,catalogue]

theorem typedMultiples_span (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (fs : List (SparsePolynomial (Fin n) d))
    (hfs : ∀ f : MvPolynomial (Fin n) ℚ, f ∈ fs.map SparsePolynomial.toMvPolynomial ↔
      f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex I ∧ f.totalDegree≤d) :
    Submodule.span ℚ {f | f ∈ (typedMultiples e fs).map SparsePolynomial.toMvPolynomial}=Groebner.truncatedIdealSpace I d := by
  classical
  have hgood (f : SparsePolynomial (Fin n) d) (hf : f ∈ fs) : f.toMvPolynomial ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex I :=
    ((hfs f.toMvPolynomial).mp (List.mem_map.mpr ⟨f,hf,rfl⟩)).1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    change p ∈ fs.flatMap (fun f => List.ofFn (fun i => guarded e f (e i))) at hp
    obtain ⟨f,hf,hmem⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
    rw [guarded_polynomial e f (hgood f hf).2.1]
    split_ifs with h
    · refine ⟨I.mul_mem_left _ (hgood f hf).1,?_⟩
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
      exact h
    · exact ⟨I.zero_mem,by simp⟩
  · rw [← Groebner.span_boundedGroebnerMultiples I d]
    apply Submodule.span_le.mpr
    rintro g ⟨f,hf,α,hdeg,rfl⟩
    have hfd : f.totalDegree≤d := by omega
    obtain ⟨p,hp,hpf⟩ := List.mem_map.mp ((hfs f).mpr ⟨hf,hfd⟩)
    let a : BoundedMonomial (Fin n) d := ⟨α,by change α.degree≤d; omega⟩
    have hin : guarded e p a ∈ typedMultiples e fs := List.mem_flatMap.mpr ⟨p,hp,
      List.mem_ofFn.mpr ⟨e.symm a,by simp⟩⟩
    have heq : (guarded e p a).toMvPolynomial=MvPolynomial.monomial α 1*f := by
      rw [guarded_polynomial e p (hgood p hp).2.1,hpf,if_pos hdeg]
    exact Submodule.subset_span (List.mem_map.mpr ⟨guarded e p a,hin,heq⟩)

end ImpDichotomy.Complexity.PolynomialMultiplesMachine

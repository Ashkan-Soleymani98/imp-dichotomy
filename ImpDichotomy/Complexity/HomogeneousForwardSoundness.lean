import ImpDichotomy.Complexity.HomogeneousForwardSemantics
import ImpDichotomy.Complexity.HomogeneousSourceQuery
import ImpDichotomy.Complexity.HomogeneousBinaryValidity

/-! # Every satisfying actual forward output witnesses original nonmembership -/

namespace ImpDichotomy.Complexity.HomogeneousForwardSoundness

open Reduction.Homogeneous BinaryInput.Unbounded
open HomogeneousForwardSemantics
noncomputable section

variable {D : Type} [Fintype D] {Γ : Language D} {d : ℕ}

def rawIndex (q : Input Γ d) (i : Fin q.polynomial.terms.length) : Fin (eraseInput q).2.2.length :=
  ⟨i.val,by simpa only [eraseInput,List.length_map] using i.isLt⟩

theorem raw_term_get (q : Input Γ d) (i : Fin q.polynomial.terms.length) :
    (eraseInput q).2.2.get (rawIndex q i)=eraseTerm (q.polynomial.terms.get i) := by
  simp only [eraseInput,rawIndex,List.get_eq_getElem,List.getElem_map]

def inputs (q : Input Γ d) (φ : ℕ → ℚ) : Unit ⊕ Fin (Fintype.card (HomogeneousSourceQuery.Nonconstant q)) → ℚ
  | .inl _ => φ 1
  | .inr j => φ ((HomogeneousMetadataMachine.metadata (eraseInput q)).1+
      ((Fintype.equivFin (HomogeneousSourceQuery.Nonconstant q)).symm j).val.val)

def values (q : Input Γ d) (φ : ℕ → ℚ) : EncodingValues (HomogeneousSourceQuery.query q) where
  scale := φ 1
  base x := φ (2+x.val)
  monomial j := inputs q φ (.inr j)
  gates := (HomogeneousSourceQuery.query q).circuit.run (inputs q φ)

theorem values_inputs (q : Input Γ d) (φ : ℕ → ℚ) : (values q φ).inputs=inputs q φ := by
  funext j
  rcases j with u|j
  · cases u; rfl
  · rfl

theorem input_term (q : Input Γ d) (φ : ℕ → ℚ) (i : Fin q.polynomial.terms.length) :
    inputs q φ (HomogeneousSourceQuery.termRef q i)=φ (sourceName (eraseTerm (q.polynomial.terms.get i)) i.val
      (HomogeneousMetadataMachine.metadata (eraseInput q))) := by
  unfold HomogeneousSourceQuery.termRef
  split_ifs with hi
  · have hl : (HomogeneousSourceQuery.factors q i).length=0:=by rw [hi];rfl
    change φ 1=φ (if (HomogeneousSourceQuery.factors q i).length=0 then 1 else _)
    rw [if_pos hl]
  · have hl : (HomogeneousSourceQuery.factors q i).length≠0:=fun h => hi (List.length_eq_zero.mp h)
    change φ ((HomogeneousMetadataMachine.metadata (eraseInput q)).1+
      ((Fintype.equivFin (HomogeneousSourceQuery.Nonconstant q)).symm
        (Fintype.equivFin (HomogeneousSourceQuery.Nonconstant q) ⟨i,hi⟩)).val.val)=
      φ (if (HomogeneousSourceQuery.factors q i).length=0 then 1 else _)
    rw [Equiv.symm_apply_apply,if_neg hl]
    rfl

theorem summands_erased (q : Input Γ d) (φ : ℕ → ℚ) : summands (eraseInput q) φ=
    List.ofFn (fun i : Fin q.polynomial.terms.length => (q.polynomial.terms.get i).coefficient.value*
      φ (sourceName (eraseTerm (q.polynomial.terms.get i)) i.val (HomogeneousMetadataMachine.metadata (eraseInput q)))) := by
  apply List.ext_getElem
  · simp only [summands,eraseInput,List.length_ofFn,List.length_map]
  · intro i hi hj
    simp only [summands,List.getElem_ofFn,eraseInput,List.length_map,List.get_eq_getElem,List.getElem_map,eraseTerm,Fin.coe_cast]

theorem values_final (q : Input Γ d) (φ : ℕ → ℚ) :
    (values q φ).finalValue=(summands (eraseInput q) φ).sum := by
  rw [EncodingValues.finalValue,values_inputs]
  change (CircuitProgram.linearCombination (.inl ()) (HomogeneousSourceQuery.terms q).reverse).output (inputs q φ)=_
  rw [CircuitProgram.linearCombination_output,List.map_reverse,List.sum_reverse,summands_erased]
  simp only [HomogeneousSourceQuery.terms,List.map_ofFn,Function.comp_def,input_term,smul_eq_mul]

theorem domain_at (label : D → ℚ) (raw : InputData) (φ : ℕ → ℚ) (h : Satisfies Γ d label raw φ) (i : Fin raw.1.length) :
    Fin.cons (φ 1) (fun _ : Fin 1 => φ (2+i.val))∈scaledTable label (Finset.univ : Finset (Fin 1 → D)) := by
  have hm:=RationalRowMachine.mapFrom_ofFn (HomogeneousMetadataMachine.domainEntry Γ d) () 0 raw.1.length raw.1.get
  rw [List.ofFn_get] at hm
  have hh:=h.domains (HomogeneousMetadataMachine.domainEntry Γ d (raw.1.get i,(0+i.val,()))) (by
    rw [HomogeneousMetadataMachine.domains,hm]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩)
  have he : NumberedRational.Holds (fixedLanguage Γ d label) φ (HomogeneousTableMachine.tag Γ d (.inl (.inl ())),[1,2+i.val]) := by
    simpa only [HomogeneousMetadataMachine.domainEntry,Nat.zero_add,Nat.add_comm] using hh
  exact (HomogeneousTableMachine.holds_domain Γ d label φ i.val).mp he

theorem encoded_values (label : D → ℚ) (q : Input Γ d) (φ : ℕ → ℚ)
    (h : Satisfies Γ d label (eraseInput q) φ) :
    EncodedSatisfies q.instance label (HomogeneousSourceQuery.query q) (values q φ) := by
  constructor
  · intro x
    exact domain_at label (eraseInput q) φ h x
  · intro c hc
    change c∈q.constraints at hc
    have hh:=h.original (eraseConstraint c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    exact (HomogeneousTableMachine.holds_original Γ d label φ c).mp hh
  · intro j
    let ni:=(Fintype.equivFin (HomogeneousSourceQuery.Nonconstant q)).symm j
    let xs:=HomogeneousSourceQuery.factors q ni.val
    let sh:=HomogeneousSourceQuery.shape q ni
    let out:=(HomogeneousMetadataMachine.metadata (eraseInput q)).1+ni.val.val
    have ht:=h.terms (rawIndex q ni.val)
    have hm : ∀ c∈HomogeneousTableMachine.monomial Γ d ((some sh,FiniteSupportMachine.normalize xs),out),
        NumberedRational.Holds (fixedLanguage Γ d label) φ c := by
      have hh:=ht.monomial
      rw [raw_term_get] at hh
      change (∀ c∈HomogeneousTableMachine.monomial Γ d (HomogeneousMonomialMachine.describe d xs,out),_) at hh
      rw [HomogeneousMonomialMachine.describe_of_bounded_nonempty d xs ni.property (HomogeneousSourceQuery.factors_degree q ni.val)] at hh
      exact hh
    have hscope : List.ofFn (fun k : Fin sh.arity => (FiniteSupportMachine.normalize xs).get k)=FiniteSupportMachine.normalize xs := List.ofFn_get _
    have hh:=(HomogeneousTableMachine.holds_monomial Γ d label φ sh
      (fun k => (FiniteSupportMachine.normalize xs).get k) out).mp (by rw [hscope];exact hm)
    exact hh
  · rw [values_inputs]
    exact (HomogeneousSourceQuery.query q).circuit.run_satisfies (inputs q φ)
  · rw [values_final]
    exact h.sum_nonzero

theorem raw_solution_nonmembership (label : D → ℚ) (hinj : Function.Injective label) (q : Input Γ d) (φ : ℕ → ℚ)
    (h : φ∈NumberedRational.Solutions (fixedLanguage Γ d label) (HomogeneousForwardMachine.write Γ d (eraseInput q))) :
    q.polynomial.toMvPolynomial∉q.instance.vanishingIdeal label := by
  have he:=(encoded_values label q φ ((satisfies_iff Γ d label (eraseInput q) φ).mp h)).nonmembership hinj
  obtain ⟨ψ,hψ,hne⟩:=(not_mem_vanishingIdeal_iff q.instance label _).mp he
  apply (not_mem_vanishingIdeal_iff q.instance label _).mpr
  refine ⟨ψ,hψ,?_⟩
  have hvalue : evaluate label ψ (HomogeneousSourceQuery.query q).polynomial=evaluate label ψ q.polynomial.toMvPolynomial :=
    (HomogeneousSourceQuery.eval_query q (label ∘ ψ)).trans (SparsePolynomial.eval_toMvPolynomial q.polynomial (label ∘ ψ)).symm
  intro hz
  exact hne (hvalue.trans hz)

theorem raw_satisfiable_nonmembership (label : D → ℚ) (hinj : Function.Injective label) (q : Input Γ d)
    (h : (NumberedRational.Solutions (fixedLanguage Γ d label) (HomogeneousForwardMachine.write Γ d (eraseInput q))).Nonempty) :
    q.polynomial.toMvPolynomial∉q.instance.vanishingIdeal label := by
  obtain ⟨φ,hφ⟩:=h
  exact raw_solution_nonmembership label hinj q φ hφ

end
end ImpDichotomy.Complexity.HomogeneousForwardSoundness

import ImpDichotomy.Complexity.HomogeneousForwardWitnesses
import ImpDichotomy.Complexity.HomogeneousSourceQuery
import ImpDichotomy.Complexity.UnboundedInputValidation

/-!
# Actual rational witnesses for every nonzero source evaluation

Source labels occupy the literal base names, the common scale is1, each
monomial slot is its factor product, and the final accumulator is the
source polynomial value. Canonical raw addition-chain traces fill the
disjoint auxiliary blocks. The constructed natural-name valuation is an
actual solution of the literal finite numbered output of the writer.
-/

namespace ImpDichotomy.Complexity.HomogeneousForwardCompleteness

open Reduction.Homogeneous HomogeneousForwardSemantics HomogeneousForwardWitnesses
open HomogeneousMetadataMachine
noncomputable section

abbrev Raw := BinaryInput.Unbounded.InputData

variable {D : Type} [Fintype D]

def baseValues {n : ℕ} (label : D → ℚ) (ψ : Fin n → D) : ℕ → ℚ :=
  HomogeneousSourceQuery.natValues (label ∘ ψ)

theorem baseValues_fin {n : ℕ} (label : D → ℚ) (ψ : Fin n → D) (i : Fin n) :
    baseValues label ψ i.val=label (ψ i) := HomogeneousSourceQuery.natValues_fin _ i

theorem holds_domain (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (raw : Raw) (ψ : Fin raw.1.length → D) (i : Fin raw.1.length) :
    NumberedRational.Holds (fixedLanguage Γ d label) (valuation raw (baseValues label ψ))
      (HomogeneousTableMachine.tag Γ d (.inl (.inl ())),[1,2+i.val]) := by
  rw [HomogeneousTableMachine.holds_domain,valuation_scale,valuation_base]
  apply (mem_scaledTable label _ _).mpr
  refine ⟨fun _ => ψ i,Finset.mem_univ _,?_⟩
  intro j
  simp only [Fin.cons_succ,Fin.cons_zero,one_mul,baseValues_fin]

theorem holds_domains (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (raw : Raw) (ψ : Fin raw.1.length → D) :
    ∀ c∈HomogeneousMetadataMachine.domains Γ d raw.1,
      NumberedRational.Holds (fixedLanguage Γ d label) (valuation raw (baseValues label ψ)) c := by
  have hm := RationalRowMachine.mapFrom_ofFn (HomogeneousMetadataMachine.domainEntry Γ d) ()
    0 raw.1.length raw.1.get
  rw [List.ofFn_get] at hm
  intro c hc
  rw [HomogeneousMetadataMachine.domains,hm] at hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  simpa only [HomogeneousMetadataMachine.domainEntry,Nat.zero_add,Nat.add_comm i.val 2] using
    holds_domain Γ d label raw ψ i

theorem holds_original (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (raw : Raw) (ψ : Fin raw.1.length → D) (c : Constraint Γ (Fin raw.1.length))
    (hc : (ψ ∘ c.scope)∈Γ.table c.symbol) :
    NumberedRational.Holds (fixedLanguage Γ d label) (valuation raw (baseValues label ψ))
      (HomogeneousTableMachine.original Γ d (BinaryInput.Unbounded.eraseConstraint c)) := by
  rw [HomogeneousTableMachine.holds_original,valuation_scale]
  apply (mem_scaledTable label _ _).mpr
  refine ⟨ψ ∘ c.scope,hc,?_⟩
  intro i
  simp only [Fin.cons_succ,Fin.cons_zero,valuation_base,baseValues_fin,one_mul,Function.comp_def]

theorem holds_monomial (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (raw : Raw) (ψ : Fin raw.1.length → D) (i : Fin raw.2.2.length)
    (ht : BinaryInput.Unbounded.TermValid raw.1.length d (raw.2.2.get i)) :
    ∀ c∈HomogeneousTableMachine.monomial Γ d
      (HomogeneousMonomialMachine.describe d (raw.2.2.get i).2,monoName i.val (metadata raw)),
      NumberedRational.Holds (fixedLanguage Γ d label) (valuation raw (baseValues label ψ)) c := by
  classical
  let t := raw.2.2.get i
  by_cases hempty : t.2=[]
  · simp only [t,hempty,HomogeneousMonomialMachine.describe,HomogeneousMonomialMachine.shape_nil,
      HomogeneousTableMachine.monomial_none,List.not_mem_nil,forall_false,implies_true]
  · let s := HomogeneousMonomialMachine.factorShape d t.2 hempty ht.1
    let scope : Fin s.arity → ℕ := (FiniteSupportMachine.normalize t.2).get
    have hscope (j : Fin s.arity) : scope j<raw.1.length := by
      apply ht.2
      exact (HomogeneousMonomialMachine.normalized_mem t.2 _).mp (List.get_mem _ j)
    let finiteScope : Fin s.arity → Fin raw.1.length := fun j => ⟨scope j,hscope j⟩
    let source := ψ ∘ finiteScope
    have hword : List.ofFn scope=FiniteSupportMachine.normalize t.2 := List.ofFn_get _
    have hshape := HomogeneousMonomialMachine.describe_of_bounded_nonempty d t.2 hempty ht.1
    change ∀ c∈HomogeneousTableMachine.monomial Γ d
      (HomogeneousMonomialMachine.describe d t.2,monoName i.val (metadata raw)),_
    rw [hshape,←hword]
    apply (HomogeneousTableMachine.holds_monomial Γ d label (valuation raw (baseValues label ψ))
      s scope (monoName i.val (metadata raw))).mpr
    have hbase : (fun j => valuation raw (baseValues label ψ) (2+scope j))=label ∘ source := by
      funext j
      exact (valuation_base raw (baseValues label ψ) (finiteScope j)).trans (baseValues_fin label ψ (finiteScope j))
    rw [valuation_scale,hbase]
    have hmono : valuation raw (baseValues label ψ) (monoName i.val (metadata raw))=
        HomogeneousForwardWitnesses.monomialValue (baseValues label ψ) t := valuation_monomial raw _ i
    rw [hmono]
    apply (s.mem_table_iff label _).mpr
    refine ⟨source,?_,?_⟩
    · intro j
      simp only [Fin.cons_succ,Fin.cons_zero,Fin.snoc_castSucc,one_mul,Function.comp_def]
    · simp only [Fin.cons_last,Fin.snoc_last,Fin.cons_zero,one_mul]
      have heq : (label ∘ source)=(fun j => baseValues label ψ (scope j)) := by
        funext j
        exact (baseValues_fin label ψ (finiteScope j)).symm
      rw [heq]
      exact (HomogeneousMonomialMachine.factorShape_value d t.2 hempty ht.1 (baseValues label ψ)).symm

theorem erased_termValue {n d : ℕ} (label : D → ℚ) (ψ : Fin n → D) (t : Term (Fin n) d) :
    termValue (baseValues label ψ) (BinaryInput.Unbounded.eraseTerm t)=t.value (label ∘ ψ) := by
  rw [Term.value,Algorithm.monomialValue_eq_prod]
  simp only [termValue,HomogeneousForwardWitnesses.monomialValue,BinaryInput.Unbounded.eraseTerm,List.map_map,Function.comp_def,baseValues_fin]

theorem termValues_erase (Γ : Language D) (d : ℕ) (label : D → ℚ) (q : Input Γ d)
    (ψ : Fin q.declarations.length → D) :
    termValues (BinaryInput.Unbounded.eraseInput q) (baseValues label ψ)=
      q.polynomial.terms.map (fun t => t.value (label ∘ ψ)) := by
  simp only [termValues,BinaryInput.Unbounded.eraseInput,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact erased_termValue label ψ t

theorem solutions_nonempty (Γ : Language D) (d : ℕ) (label : D → ℚ) (q : Input Γ d)
    (ψ : Fin q.declarations.length → D) (hψ : ψ∈q.instance.Solutions)
    (hnonzero : q.polynomial.value (label ∘ ψ)≠0) :
    (NumberedRational.Solutions (fixedLanguage Γ d label)
      (HomogeneousForwardMachine.write Γ d (BinaryInput.Unbounded.eraseInput q))).Nonempty := by
  let raw := BinaryInput.Unbounded.eraseInput q
  let base := baseValues label ψ
  refine ⟨valuation raw base,(satisfies_iff Γ d label raw _).mpr ?_⟩
  refine ⟨holds_domains Γ d label raw ψ,?_,valuation_initial_holds raw base,?_,?_⟩
  · intro c hc
    change c∈q.constraints.map BinaryInput.Unbounded.eraseConstraint at hc
    obtain ⟨original,hcSource,hcEq⟩ := List.mem_map.mp hc
    rw [←hcEq]
    exact holds_original Γ d label raw ψ original (hψ original hcSource)
  · intro i
    refine ⟨holds_monomial Γ d label raw ψ i ?_,valuation_scaling_holds raw base i,valuation_addition raw base i⟩
    exact (BinaryInput.Unbounded.valid_erase Γ d q).2 _ (List.get_mem _ i)
  · rw [valuation_even_gate raw base raw.2.2.length le_rfl]
    rw [List.take_of_length_le (by simpa only [termValues,List.length_map] using
      (le_rfl : raw.2.2.length≤raw.2.2.length))]
    change (termValues (BinaryInput.Unbounded.eraseInput q) (baseValues label ψ)).sum≠0
    rw [termValues_erase]
    exact hnonzero

end
end ImpDichotomy.Complexity.HomogeneousForwardCompleteness

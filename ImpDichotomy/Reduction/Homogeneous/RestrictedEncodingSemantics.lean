import ImpDichotomy.Reduction.Homogeneous.CircuitPolynomials

/-!
# Exact semantics of the restricted homogeneous circuit encoding

This theorem concerns the displayed roles of variables and the actual
backwards-referencing circuit. Rational scaling gates retain their exact
equations here; compiling them to addition-only constraints and proving
binary runtime are separate obligations.
-/

namespace ImpDichotomy.Reduction.Homogeneous

noncomputable section

structure EncodingValues {X : Type} {d : ℕ} (Q : CircuitQuery X d) where
  scale : ℚ
  base : X → ℚ
  monomial : Fin Q.monomialCount → ℚ
  gates : Fin Q.gateCount → ℚ

namespace EncodingValues

def inputs {X : Type} {d : ℕ} {Q : CircuitQuery X d} (v : EncodingValues Q) :
    Unit ⊕ Fin Q.monomialCount → ℚ := Sum.elim (fun _ => v.scale) v.monomial

def finalValue {X : Type} {d : ℕ} {Q : CircuitQuery X d} (v : EncodingValues Q) : ℚ :=
  Sum.elim v.inputs v.gates Q.outputRef

end EncodingValues

structure EncodedSatisfies {D X : Type} [Fintype D] {Γ : Language D}
    (P : Instance Γ X) (label : D → ℚ) {d : ℕ} (Q : CircuitQuery X d)
    (v : EncodingValues Q) : Prop where
  domains : ∀ x,Fin.cons v.scale (fun _ : Fin 1 => v.base x)∈
    scaledTable label (Finset.univ : Finset (Fin 1 → D))
  constraints : ∀ c∈P.constraints,Fin.cons v.scale (v.base ∘ c.scope)∈scaledTable label (Γ.table c.symbol)
  monomials : ∀ i,Fin.cons v.scale
    (Fin.snoc (v.base ∘ (Q.monomials i).scope) (v.monomial i))∈(Q.monomials i).shape.table label
  gates : Q.circuit.Satisfies v.inputs v.gates
  final_nonzero : v.finalValue≠0

namespace EncodedSatisfies

variable {D X : Type} [Fintype D] {Γ : Language D} {P : Instance Γ X}
  {label : D → ℚ} {d : ℕ} {Q : CircuitQuery X d} {v : EncodingValues Q}

theorem final_eq_circuit (h : EncodedSatisfies P label Q v) :
    v.finalValue=Q.circuit.output Q.outputRef v.inputs := by
  rw [EncodingValues.finalValue,(Q.circuit.satisfies_iff v.inputs v.gates).mp h.gates]
  rfl

theorem scale_ne_zero (h : EncodedSatisfies P label Q v) : v.scale≠0 := by
  intro hw
  have hm : ∀ i,v.monomial i=0 := by
    intro i
    have heq := (Q.monomials i).shape.table_zero_scale label (h.monomials i) hw
    have hlast := congrFun heq (Fin.last ((Q.monomials i).shape.arity+1))
    simpa using hlast
  have hin : v.inputs=(fun _ => 0) := by
    funext i
    cases i with
    | inl i => exact hw
    | inr i => exact hm i
  apply h.final_nonzero
  rw [h.final_eq_circuit,hin]
  exact Q.circuit.output_zero Q.outputRef

theorem exists_base_assignment (h : EncodedSatisfies P label Q v) :
    ∃ φ : X → D,∀ x,v.base x=v.scale*label (φ x) := by
  have hx : ∀ x,∃ a : D,v.base x=v.scale*label a := by
    intro x
    obtain ⟨a,_,ha⟩ := (mem_scaledTable label _ _).mp (h.domains x)
    exact ⟨a 0,by simpa using ha 0⟩
  exact ⟨fun x => Classical.choose (hx x),fun x => Classical.choose_spec (hx x)⟩

theorem original_solution (h : EncodedSatisfies P label Q v) (hinj : Function.Injective label)
    (φ : X → D) (hbase : ∀ x,v.base x=v.scale*label (φ x)) : φ∈P.Solutions := by
  intro c hc
  obtain ⟨a,ha,heq⟩ := (mem_scaledTable label _ _).mp (h.constraints c hc)
  have hφ : (φ ∘ c.scope)=a := by
    funext i
    apply hinj
    apply mul_left_cancel₀ h.scale_ne_zero
    simpa only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ,hbase] using heq i
  change (φ ∘ c.scope)∈Γ.table c.symbol
  rw [hφ]
  exact ha

theorem inputs_eq_scaled (h : EncodedSatisfies P label Q v) (hinj : Function.Injective label)
    (φ : X → D) (hbase : ∀ x,v.base x=v.scale*label (φ x)) :
    v.inputs=(fun i => v.scale • Q.inputValues (label ∘ φ) i) := by
  have hm : ∀ i,v.monomial i=v.scale*(Q.monomials i).shape.value
      ((label ∘ φ) ∘ (Q.monomials i).scope) := by
    intro i
    have hrow : Fin.cons v.scale
        (Fin.snoc (fun j => v.scale*label (φ ((Q.monomials i).scope j))) (v.monomial i))∈
        (Q.monomials i).shape.table label := by
      simpa only [Function.comp_def,hbase] using h.monomials i
    exact ((Q.monomials i).shape.table_nonzero_iff label hinj v.scale (v.monomial i)
      h.scale_ne_zero (φ ∘ (Q.monomials i).scope)).mp hrow
  funext i
  cases i with
  | inl i => simp [EncodingValues.inputs,CircuitQuery.inputValues]
  | inr i => exact hm i

theorem final_eq_scaled_polynomial (h : EncodedSatisfies P label Q v)
    (hinj : Function.Injective label) (φ : X → D)
    (hbase : ∀ x,v.base x=v.scale*label (φ x)) :
    v.finalValue=v.scale*evaluate label φ Q.polynomial := by
  rw [h.final_eq_circuit,h.inputs_eq_scaled hinj φ hbase,Q.circuit.output_smul]
  rw [evaluate,Q.eval_polynomial]
  rfl

theorem nonmembership (h : EncodedSatisfies P label Q v) (hinj : Function.Injective label) :
    Q.polynomial∉P.vanishingIdeal label := by
  obtain ⟨φ,hbase⟩ := h.exists_base_assignment
  rw [not_mem_vanishingIdeal_iff]
  refine ⟨φ,h.original_solution hinj φ hbase,?_⟩
  intro hz
  apply h.final_nonzero
  rw [h.final_eq_scaled_polynomial hinj φ hbase,hz,mul_zero]

end EncodedSatisfies

namespace CircuitQuery

def witnessValues {D X : Type} {d : ℕ} (Q : CircuitQuery X d) (label : D → ℚ)
    (φ : X → D) : EncodingValues Q where
  scale := 1
  base := label ∘ φ
  monomial i := (Q.monomials i).shape.value ((label ∘ φ) ∘ (Q.monomials i).scope)
  gates := Q.circuit.run (Q.inputValues (label ∘ φ))

theorem witnessValues_satisfies {D X : Type} [Fintype D] {Γ : Language D}
    (P : Instance Γ X) (label : D → ℚ) {d : ℕ} (Q : CircuitQuery X d)
    (φ : X → D) (hφ : φ∈P.Solutions) (hquery : evaluate label φ Q.polynomial≠0) :
    EncodedSatisfies P label Q (Q.witnessValues label φ) := by
  classical
  constructor
  · intro x
    rw [mem_scaledTable]
    exact ⟨fun _ => φ x,Finset.mem_univ _,by intro i; simp [witnessValues]⟩
  · intro c hc
    rw [mem_scaledTable]
    exact ⟨φ ∘ c.scope,hφ c hc,by intro i; simp [witnessValues]⟩
  · intro i
    rw [MonomialShape.mem_table_iff]
    refine ⟨φ ∘ (Q.monomials i).scope,?_,?_⟩
    · intro j
      simp [witnessValues]
    · simp [witnessValues,Function.comp_def]
  · exact Q.circuit.run_satisfies (Q.inputValues (label ∘ φ))
  · change Q.circuit.output Q.outputRef (Q.inputValues (label ∘ φ))≠0
    rw [← Q.eval_polynomial]
    exact hquery

theorem encoded_satisfiable_iff {D X : Type} [Fintype D] {Γ : Language D}
    (P : Instance Γ X) (label : D → ℚ) (hinj : Function.Injective label)
    {d : ℕ} (Q : CircuitQuery X d) :
    (∃ v : EncodingValues Q,EncodedSatisfies P label Q v) ↔
      Q.polynomial∉P.vanishingIdeal label := by
  constructor
  · rintro ⟨v,hv⟩
    exact hv.nonmembership hinj
  · intro h
    obtain ⟨φ,hφ,hquery⟩ := (not_mem_vanishingIdeal_iff P label Q.polynomial).mp h
    exact ⟨Q.witnessValues label φ,Q.witnessValues_satisfies P label φ hφ hquery⟩

end CircuitQuery

end
end ImpDichotomy.Reduction.Homogeneous

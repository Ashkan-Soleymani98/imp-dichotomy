import ImpDichotomy.Reduction.Homogeneous.AdditionCircuitCompiler
import ImpDichotomy.Reduction.Homogeneous.TableConstraints
import ImpDichotomy.Reduction.Homogeneous.RestrictedEncodingSemantics

/-! # A literal finite rational CSP for every restricted homogeneous circuit

All table symbols come from `fixedLanguage`. Rational scaling is compiled
into ADD alone. Exactly one final NZ constraint is emitted; circuit outputs
and fresh auxiliary variables never occur in domain or monomial tables.
-/

namespace ImpDichotomy.Reduction.Homogeneous.FiniteInstanceCompiler

open AdditionChains
noncomputable section

variable {D X : Type} [Fintype D] [Fintype X] {Γ : Language D} {d : ℕ}

abbrev Variables (Q : CircuitQuery X d) := AdditionCircuitCompiler.Var X Q.circuit

def scale (Q : CircuitQuery X d) : Variables Q := AdditionCircuitCompiler.ref (.inl (.inl ()))
def base (Q : CircuitQuery X d) (x : X) : Variables Q := AdditionCircuitCompiler.other x
def monomial (Q : CircuitQuery X d) (i : Fin Q.monomialCount) : Variables Q := AdditionCircuitCompiler.ref (.inl (.inr i))
def gate (Q : CircuitQuery X d) (i : Fin Q.gateCount) : Variables Q := AdditionCircuitCompiler.ref (.inr i)
def final (Q : CircuitQuery X d) : Variables Q := AdditionCircuitCompiler.ref Q.outputRef

def read (Q : CircuitQuery X d) (φ : Variables Q → ℚ) : EncodingValues Q where
  scale := φ (scale Q)
  base x := φ (base Q x)
  monomial i := φ (monomial Q i)
  gates i := φ (gate Q i)

theorem read_inputs (Q : CircuitQuery X d) (φ : Variables Q → ℚ) :
    (read Q φ).inputs=AdditionCircuitCompiler.inputs φ := by
  funext i
  rcases i with u|i
  · cases u; rfl
  · rfl

theorem read_final (Q : CircuitQuery X d) (φ : Variables Q → ℚ) :
    (read Q φ).finalValue=φ (final Q) := by
  have h (r : (Unit ⊕ Fin Q.monomialCount) ⊕ Fin Q.gateCount) :
      Sum.elim (read Q φ).inputs (read Q φ).gates r=φ (AdditionCircuitCompiler.ref r) := by
    rcases r with (u|i)|i
    · cases u; rfl
    · rfl
    · rfl
  exact h Q.outputRef

def domainConstraint (label : D → ℚ) (Q : CircuitQuery X d) (x : X) :
    RationalConstraint (fixedLanguage Γ d label) (Variables Q) :=
  tableConstraint Γ d label (.inl (.inl ())) (Fin.cons (scale Q) (fun _ : Fin 1 => base Q x))

def originalConstraint (label : D → ℚ) (Q : CircuitQuery X d) (c : Constraint Γ X) :
    RationalConstraint (fixedLanguage Γ d label) (Variables Q) :=
  tableConstraint Γ d label (.inl (.inr c.symbol)) (Fin.cons (scale Q) (base Q ∘ c.scope))

def monomialConstraint (label : D → ℚ) (Q : CircuitQuery X d) (i : Fin Q.monomialCount) :
    RationalConstraint (fixedLanguage Γ d label) (Variables Q) :=
  tableConstraint Γ d label (.inr (.inl (Q.monomials i).shape))
    (Fin.cons (scale Q) (Fin.snoc (base Q ∘ (Q.monomials i).scope) (monomial Q i)))

def additionConstraint (label : D → ℚ) (Q : CircuitQuery X d) (r : Row (Variables Q)) :
    RationalConstraint (fixedLanguage Γ d label) (Variables Q) :=
  tableConstraint Γ d label (.inr (.inr false)) r.scope

def nonzeroConstraint (label : D → ℚ) (Q : CircuitQuery X d) :
    RationalConstraint (fixedLanguage Γ d label) (Variables Q) :=
  tableConstraint Γ d label (.inr (.inr true)) (fun _ : Fin 1 => final Q)

def compile (P : Instance Γ X) (label : D → ℚ) (Q : CircuitQuery X d) :
    RationalInstance (fixedLanguage Γ d label) (Variables Q) := by
  classical
  exact ⟨(Finset.univ.toList.map (domainConstraint label Q)) ++
    ((P.constraints.map (originalConstraint label Q)) ++
      ((List.ofFn (monomialConstraint label Q)) ++
        (((AdditionCircuitCompiler.rows Q.circuit).map (additionConstraint label Q)) ++ [nonzeroConstraint label Q])))⟩

def ConstraintHolds (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ)
    (c : RationalConstraint (fixedLanguage Γ d label) (Variables Q)) : Prop :=
  (φ ∘ c.scope)∈(fixedLanguage Γ d label).table c.symbol

theorem domain_holds (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ) (x : X) :
    ConstraintHolds (Γ := Γ) label Q φ (domainConstraint label Q x) ↔
      Fin.cons (read Q φ).scale (fun _ : Fin 1 => (read Q φ).base x)∈
        scaledTable label (Finset.univ : Finset (Fin 1 → D)) := by
  rw [ConstraintHolds,domainConstraint,tableConstraint_holds,Fin.comp_cons]
  rfl

theorem original_holds (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ) (c : Constraint Γ X) :
    ConstraintHolds label Q φ (originalConstraint label Q c) ↔
      Fin.cons (read Q φ).scale ((read Q φ).base ∘ c.scope)∈scaledTable label (Γ.table c.symbol) := by
  rw [ConstraintHolds,originalConstraint,tableConstraint_holds,Fin.comp_cons]
  rfl

theorem monomial_holds (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ) (i : Fin Q.monomialCount) :
    ConstraintHolds (Γ := Γ) label Q φ (monomialConstraint label Q i) ↔
      Fin.cons (read Q φ).scale (Fin.snoc ((read Q φ).base ∘ (Q.monomials i).scope) ((read Q φ).monomial i))∈
        (Q.monomials i).shape.table label := by
  rw [ConstraintHolds,monomialConstraint,tableConstraint_holds,Fin.comp_cons,Fin.comp_snoc]
  rfl

theorem addition_holds (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ) (r : Row (Variables Q)) :
    ConstraintHolds (Γ := Γ) label Q φ (additionConstraint label Q r) ↔ r.Holds φ := by
  rw [ConstraintHolds,additionConstraint,tableConstraint_holds]
  exact r.holds_iff_additionTable φ |>.symm

theorem nonzero_holds (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ) :
    ConstraintHolds (Γ := Γ) label Q φ (nonzeroConstraint label Q) ↔ (read Q φ).finalValue≠0 := by
  rw [ConstraintHolds,nonzeroConstraint,tableConstraint_holds,read_final]
  rfl

theorem solution_parts (P : Instance Γ X) (label : D → ℚ) (Q : CircuitQuery X d) (φ : Variables Q → ℚ) :
    φ∈(compile P label Q).Solutions ↔
      (∀ x,Fin.cons (read Q φ).scale (fun _ : Fin 1 => (read Q φ).base x)∈
        scaledTable label (Finset.univ : Finset (Fin 1 → D))) ∧
      (∀ c∈P.constraints,Fin.cons (read Q φ).scale ((read Q φ).base ∘ c.scope)∈scaledTable label (Γ.table c.symbol)) ∧
      (∀ i,Fin.cons (read Q φ).scale (Fin.snoc ((read Q φ).base ∘ (Q.monomials i).scope) ((read Q φ).monomial i))∈
        (Q.monomials i).shape.table label) ∧
      Holds φ (AdditionCircuitCompiler.rows Q.circuit) ∧ (read Q φ).finalValue≠0 := by
  classical
  change (∀ c∈(compile P label Q).constraints,ConstraintHolds label Q φ c) ↔ _
  simp only [compile,List.forall_mem_append,List.forall_mem_map,List.forall_mem_ofFn_iff,
    Finset.mem_toList,Finset.mem_univ,true_implies,domain_holds,original_holds,monomial_holds,addition_holds,
    List.forall_mem_singleton,nonzero_holds,Holds]

theorem solution_read (P : Instance Γ X) (label : D → ℚ) (Q : CircuitQuery X d)
    (φ : Variables Q → ℚ) (h : φ∈(compile P label Q).Solutions) : EncodedSatisfies P label Q (read Q φ) := by
  obtain ⟨hd,hc,hm,hrows,hfinal⟩:=(solution_parts P label Q φ).mp h
  have hg:=(AdditionCircuitCompiler.rows_sound Q.circuit φ hrows).2
  exact ⟨hd,hc,hm,by simpa only [read_inputs] using hg,hfinal⟩

def coreValues (Q : CircuitQuery X d) (v : EncodingValues Q) :
    AdditionCircuitCompiler.Core X (Unit ⊕ Fin Q.monomialCount) Q.gateCount → ℚ
  | .inl _ => 0
  | .inr (.inl x) => v.base x
  | .inr (.inr (.inl (.inl _))) => v.scale
  | .inr (.inr (.inl (.inr i))) => v.monomial i
  | .inr (.inr (.inr i)) => v.gates i

def extendValues (Q : CircuitQuery X d) (v : EncodingValues Q) : Variables Q → ℚ :=
  AdditionCircuitCompiler.extend Q.circuit (coreValues Q v)

theorem read_extendValues (Q : CircuitQuery X d) (v : EncodingValues Q) : read Q (extendValues Q v)=v := by
  cases v
  rfl

theorem extendValues_solution (P : Instance Γ X) (label : D → ℚ) (Q : CircuitQuery X d)
    (v : EncodingValues Q) (h : EncodedSatisfies P label Q v) : extendValues Q v∈(compile P label Q).Solutions := by
  rw [solution_parts,read_extendValues]
  refine ⟨h.domains,h.constraints,h.monomials,?_,h.final_nonzero⟩
  apply AdditionCircuitCompiler.rows_complete Q.circuit (coreValues Q v) rfl
  have hi : (fun a => coreValues Q v (AdditionCircuitCompiler.coreRef (.inl a)))=v.inputs := by
    funext a
    rcases a with u|i
    · cases u; rfl
    · rfl
  rw [hi]
  exact h.gates

theorem satisfiable_iff_encoded (P : Instance Γ X) (label : D → ℚ) (Q : CircuitQuery X d) :
    (compile P label Q).Solutions.Nonempty ↔ ∃ v : EncodingValues Q,EncodedSatisfies P label Q v := by
  constructor
  · rintro ⟨φ,hφ⟩
    exact ⟨read Q φ,solution_read P label Q φ hφ⟩
  · rintro ⟨v,hv⟩
    exact ⟨extendValues Q v,extendValues_solution P label Q v hv⟩

theorem satisfiable_iff_nonmembership (P : Instance Γ X) (label : D → ℚ) (hinj : Function.Injective label)
    (Q : CircuitQuery X d) : (compile P label Q).Solutions.Nonempty ↔ Q.polynomial∉P.vanishingIdeal label :=
  (satisfiable_iff_encoded P label Q).trans (Q.encoded_satisfiable_iff P label hinj)

end
end ImpDichotomy.Reduction.Homogeneous.FiniteInstanceCompiler

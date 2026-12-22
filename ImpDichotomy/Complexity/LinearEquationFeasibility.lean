import ImpDichotomy.Complexity.LinearEquationGlobalCorrectness

/-!
# Exact quotient feasibility of the actual prime-equation output

Padded columns may be set freely. The reconstruction produces a solution
of the literal quotient instance; no lifting to the original instance is
asserted.
-/

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Algorithm Algebra CSP LinearKernelWitnessCatalogue IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def variableNumber (P : CSP.ScopedInstance (Fin n) D) : P.vars ↪ ℕ where
  toFun x := x.val.val
  inj' := by
    intro x y h
    exact Subtype.ext (Fin.ext h)

noncomputable def extendAssignment (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (φ : P.vars → Finset D)
    (hφ : ∀ x, φ x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val)) :
    ∀ p : ℕ, ℕ → ZMod p :=
  HeterogeneousAffine.globalValues (variableWitness w hm P hclosed hne) (variableNumber P) (blockWidth w hm)
    (fun x => ⟨φ x,hφ x⟩)

theorem extendAssignment_agrees (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (φ : P.vars → Finset D)
    (hφ : ∀ x, φ x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val)) :
    CoordinatesAgree w hm P hclosed hne φ hφ (extendAssignment w hm P hclosed hne φ hφ) := by
  intro x S hS j
  have he : S=variableSubset w P hclosed hne x := Subtype.ext hS
  subst S
  exact HeterogeneousAffine.globalValues_apply (variableWitness w hm P hclosed hne)
    (variableNumber P) (blockWidth w hm) (blockWidth_pos w hm)
    (fun y => dimension_le_blockWidth w hm (variableSubset w P hclosed hne y))
    (fun x => ⟨φ x,hφ x⟩) x j

noncomputable def valueAtVariable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (values : ∀ p : ℕ, ℕ → ZMod p) (x : P.vars) :
    LinearKernelCodeMachine.quotientDomain w (P.domains x.val) :=
  (variableWitness w hm P hclosed hne x).equiv.symm
    (fun j => values ((variableWitness w hm P hclosed hne x).prime j) (x.val.val*blockWidth w hm+j.val))

noncomputable def assignmentFromValues (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (values : ∀ p : ℕ, ℕ → ZMod p) : P.vars → Finset D :=
  fun x => (valueAtVariable w hm P hclosed hne values x).val

theorem assignmentFromValues_mem (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (values : ∀ p : ℕ, ℕ → ZMod p) (x : P.vars) :
    assignmentFromValues w hm P hclosed hne values x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val) :=
  (valueAtVariable w hm P hclosed hne values x).property

theorem assignmentFromValues_agrees (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (values : ∀ p : ℕ, ℕ → ZMod p) :
    CoordinatesAgree w hm P hclosed hne (assignmentFromValues w hm P hclosed hne values)
      (assignmentFromValues_mem w hm P hclosed hne values) values := by
  intro x S hS j
  have he : S=variableSubset w P hclosed hne x := Subtype.ext hS
  subst S
  exact (congrFun ((variableWitness w hm P hclosed hne x).equiv.apply_symm_apply
    (fun j => values ((variableWitness w hm P hclosed hne x).prime j) (x.val.val*blockWidth w hm+j.val))) j).symm

theorem quotient_satisfiable_iff_equations_of_nonempty (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty ↔
      ∃ values : ∀ p : ℕ, ℕ → ZMod p,
        ∀ e∈(LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm) raw).2.2,
          e.Holds values := by
  constructor
  · rintro ⟨φ,hφ⟩
    refine ⟨extendAssignment w hm P hclosed hne φ hφ.1,?_⟩
    exact (all_equations_iff w hm P hclosed hne hbound htables raw hraw φ hφ.1 _
      (extendAssignment_agrees w hm P hclosed hne φ hφ.1)).mp hφ
  · rintro ⟨values,hvalues⟩
    refine ⟨assignmentFromValues w hm P hclosed hne values,?_⟩
    exact (all_equations_iff w hm P hclosed hne hbound htables raw hraw _
      (assignmentFromValues_mem w hm P hclosed hne values) values
      (assignmentFromValues_agrees w hm P hclosed hne values)).mpr hvalues

theorem quotient_solution_nonemptyDomains (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hsat : (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty) : P.NonemptyDomains := by
  obtain ⟨φ,hφ⟩:=hsat
  intro x hx
  apply Finset.card_pos.mp
  exact (Finset.card_pos.mpr ⟨φ ⟨x,hx⟩,hφ.1 ⟨x,hx⟩⟩).trans_le
    (LinearKernelCodeMachine.quotientDomain_card_le w (P.domains x) (hclosed x))

/-- Full guarded correctness, including declared empty and inactive domains. -/
theorem quotient_satisfiable_iff_output (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty ↔
      (LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm) raw).1=true ∧
      ∃ values : ∀ p : ℕ, ℕ → ZMod p,
        ∀ e∈(LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm) raw).2.2,
          e.Holds values := by
  constructor
  · intro hsat
    have hne:=quotient_solution_nonemptyDomains w P hclosed hsat
    exact ⟨(feasible_represents P raw hraw).mpr hne,
      (quotient_satisfiable_iff_equations_of_nonempty w hm P hclosed hne hbound htables raw hraw).mp hsat⟩
  · rintro ⟨hfeasible,hvalues⟩
    have hne: P.NonemptyDomains:=(feasible_represents P raw hraw).mp hfeasible
    exact (quotient_satisfiable_iff_equations_of_nonempty w hm P hclosed hne hbound htables raw hraw).mpr hvalues

end ImpDichotomy.Complexity.LinearEquationDictionary

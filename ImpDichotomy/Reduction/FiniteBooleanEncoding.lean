import ImpDichotomy.Algorithm.NumberedSingletons
import ImpDichotomy.Complexity.MachineBooleanBlocks

/-! # Faithful one-hot Boolean encoding of any fixed finite CSP language

Every declared source variable receives a universe constraint. In particular,
an empty source domain forbids every nonempty variable set; no dummy value or
extra Boolean variable is introduced. Nullary constraints retain their truth.
-/

namespace ImpDichotomy.Reduction.FiniteBooleanCoding

open Algorithm.NumberedSingletons Complexity

variable {E X : Type} [Fintype E] {k : ℕ}

def code (enumeration : E ≃ Fin k) (e : E) (i : Fin k) : Fin 2 :=
  if i = enumeration e then 1 else 0

omit [Fintype E] in
theorem code_injective (enumeration : E ≃ Fin k) : Function.Injective (code enumeration) := by
  intro x y h
  have hi := congrFun h (enumeration x)
  by_cases heq : enumeration x = enumeration y
  · exact enumeration.injective heq
  · simp [code, heq] at hi

def sourceArity (Γ : Language E) : Fin Γ.relationCount ⊕ Fin 1 → ℕ
  | .inl r => Γ.arity r
  | .inr _ => 1

noncomputable def sourceTable (Γ : Language E) :
    (r : Fin Γ.relationCount ⊕ Fin 1) → Finset (Fin (sourceArity Γ r) → E)
  | .inl r => Γ.table r
  | .inr _ => Finset.univ

def familyArity (Γ : Language E) (r : Fin Γ.relationCount ⊕ Fin 1) : ℕ :=
  Fintype.card (Fin (sourceArity Γ r) × Fin k)

noncomputable def familyTable (Γ : Language E) (enumeration : E ≃ Fin k)
    (r : Fin Γ.relationCount ⊕ Fin 1) : Finset (Fin (familyArity (k := k) Γ r) → Fin 2) := by
  classical
  exact Finset.univ.filter (fun bits => ∃ rows : Fin (sourceArity Γ r) → E,
    rows ∈ sourceTable Γ r ∧ ∀ p : Fin (sourceArity Γ r) × Fin k,
      code enumeration (rows p.1) p.2 = bits (Fintype.equivFin _ p))

noncomputable def language (Γ : Language E) (enumeration : E ≃ Fin k) : Language (Fin 2) :=
  numberedLanguage finSumFinEquiv (familyArity (k := k) Γ) (familyTable Γ enumeration)

noncomputable def constraint (Γ : Language E) (enumeration : E ≃ Fin k)
    (r : Fin Γ.relationCount ⊕ Fin 1) (scope : Fin (sourceArity Γ r) → X) :
    Constraint (language Γ enumeration) (X × Fin k) :=
  numberedConstraint finSumFinEquiv (familyArity (k := k) Γ) (familyTable Γ enumeration) r
    (fun j => let p := (Fintype.equivFin (Fin (sourceArity Γ r) × Fin k)).symm j
      (scope p.1, p.2))

theorem constraint_satisfied_iff (Γ : Language E) (enumeration : E ≃ Fin k)
    (r : Fin Γ.relationCount ⊕ Fin 1) (scope : Fin (sourceArity Γ r) → X)
    (assignment : X × Fin k → Fin 2) :
    (constraint Γ enumeration r scope).Satisfied assignment ↔
      ∃ rows : Fin (sourceArity Γ r) → E, rows ∈ sourceTable Γ r ∧
        ∀ j col, code enumeration (rows j) col = assignment (scope j, col) := by
  classical
  rw [constraint, numberedConstraint_satisfied_iff]
  simp only [familyTable, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨rows, hr, heq⟩
    exact ⟨rows, hr, fun j col => heq (j, col)⟩
  · rintro ⟨rows, hr, heq⟩
    exact ⟨rows, hr, fun p => heq p.1 p.2⟩

noncomputable def originalConstraint (Γ : Language E) (enumeration : E ≃ Fin k)
    (c : Constraint Γ X) : Constraint (language Γ enumeration) (X × Fin k) :=
  constraint Γ enumeration (.inl c.symbol) c.scope

noncomputable def domainConstraint (Γ : Language E) (enumeration : E ≃ Fin k)
    (x : X) : Constraint (language Γ enumeration) (X × Fin k) :=
  constraint Γ enumeration (.inr 0) (fun _ => x)

theorem original_satisfied_iff (Γ : Language E) (enumeration : E ≃ Fin k)
    (c : Constraint Γ X) (assignment : X × Fin k → Fin 2) :
    (originalConstraint Γ enumeration c).Satisfied assignment ↔
      ∃ rows : Fin (Γ.arity c.symbol) → E, rows ∈ Γ.table c.symbol ∧
        ∀ j col, code enumeration (rows j) col = assignment (c.scope j, col) := by
  exact constraint_satisfied_iff Γ enumeration (.inl c.symbol) c.scope assignment

theorem domain_satisfied_iff (Γ : Language E) (enumeration : E ≃ Fin k)
    (x : X) (assignment : X × Fin k → Fin 2) :
    (domainConstraint Γ enumeration x).Satisfied assignment ↔
      ∃ e : E, ∀ col, code enumeration e col = assignment (x, col) := by
  rw [domainConstraint, constraint_satisfied_iff]
  simp only [sourceArity, sourceTable]
  constructor
  · rintro ⟨rows, _, hrows⟩
    exact ⟨rows 0, hrows 0⟩
  · rintro ⟨e, he⟩
    exact ⟨fun _ => e, Finset.mem_univ _, fun _ => he⟩

noncomputable def liftInstance (Γ : Language E) (enumeration : E ≃ Fin k)
    {n : ℕ} (P : Instance Γ (Fin n)) : Instance (language Γ enumeration) (Fin n × Fin k) :=
  ⟨P.constraints.map (originalConstraint Γ enumeration) ++
    (List.finRange n).map (domainConstraint Γ enumeration)⟩

theorem satisfiable_iff (Γ : Language E) (enumeration : E ≃ Fin k)
    {n : ℕ} (P : Instance Γ (Fin n)) :
    (liftInstance Γ enumeration P).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  classical
  constructor
  · rintro ⟨assignment, h⟩
    have hex (x : Fin n) : ∃ e : E, ∀ col, code enumeration e col = assignment (x, col) :=
      (domain_satisfied_iff Γ enumeration x assignment).mp
        (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)))
    choose source hsource using hex
    refine ⟨source, ?_⟩
    intro c hc
    obtain ⟨rows, hr, hrows⟩ := (original_satisfied_iff Γ enumeration c assignment).mp
      (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    have heq : rows = source ∘ c.scope := by
      funext j
      apply code_injective enumeration
      funext col
      exact (hrows j col).trans (hsource (c.scope j) col).symm
    rw [heq] at hr
    exact hr
  · rintro ⟨source, hsource⟩
    let assignment : Fin n × Fin k → Fin 2 := fun p => code enumeration (source p.1) p.2
    refine ⟨assignment, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hc
      exact (original_satisfied_iff Γ enumeration original assignment).mpr
        ⟨source ∘ original.scope, hsource original ho, fun _ _ => rfl⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      exact (domain_satisfied_iff Γ enumeration x assignment).mpr ⟨source x, fun _ => rfl⟩

noncomputable def numbering (declarations : List Unit) :
    (Fin declarations.length × Fin k) ≃ Fin (BooleanBlockMachine.declarations k declarations).length :=
  finProdFinEquiv.trans (finCongr (BooleanBlockMachine.declarations_length k declarations).symm)

theorem numbering_val (declarations : List Unit) (x : Fin declarations.length) (col : Fin k) :
    (numbering declarations (x, col)).val = x.val * k + col.val := by
  change col.val + k * x.val = _
  ac_rfl

noncomputable def input (Γ : Language E) (enumeration : E ≃ Fin k)
    {s : ℕ} (q : Input Γ s) : Input (language Γ enumeration) 0 where
  declarations := BooleanBlockMachine.declarations k q.declarations
  constraints := ((liftInstance Γ enumeration q.instance).renameVariables (numbering q.declarations)).constraints
  polynomial := ⟨[]⟩

theorem input_satisfiable_iff (Γ : Language E) (enumeration : E ≃ Fin k)
    {s : ℕ} (q : Input Γ s) :
    (input Γ enumeration q).instance.Solutions.Nonempty ↔ q.instance.Solutions.Nonempty := by
  rw [← satisfiable_iff Γ enumeration q.instance]
  constructor
  · rintro ⟨assignment, h⟩
    exact ⟨assignment ∘ numbering q.declarations,
      ((liftInstance Γ enumeration q.instance).mem_solutions_renameVariables _ _).mp h⟩
  · rintro ⟨assignment, h⟩
    refine ⟨assignment ∘ (numbering q.declarations).symm, ?_⟩
    apply ((liftInstance Γ enumeration q.instance).mem_solutions_renameVariables _ _).mpr
    have heq : (assignment ∘ (numbering (k := k) q.declarations).symm) ∘ numbering q.declarations = assignment := by
      funext x
      exact congrArg assignment ((numbering (k := k) q.declarations).symm_apply_apply x)
    rw [heq]
    exact h

end ImpDichotomy.Reduction.FiniteBooleanCoding

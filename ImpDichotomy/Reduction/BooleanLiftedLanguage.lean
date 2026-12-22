import ImpDichotomy.Reduction.BooleanPPObstruction
import ImpDichotomy.Algorithm.NumberedSingletons

/-!
# Actual lifted finite Boolean languages

Every Boolean source variable is one full column block. An additional
unary source relation, imposed on every declared variable, ensures that
even unused variables encode actual binary polymorphisms. Lifted relations
are the previously proved finite-power invariants, with explicit numbered
coordinates and names.
-/

namespace ImpDichotomy.Reduction.BooleanInterpretation

open Algebra Algorithm.NumberedSingletons

variable {D X : Type} [Fintype D] {C : OperationClone D} {K : ℕ}

abbrev Column (D : Type) := Fin 2 → D

def sourceArity (Δ : Language (Fin 2)) : Fin Δ.relationCount ⊕ Fin 1 → ℕ
  | .inl r => Δ.arity r
  | .inr _ => 1

noncomputable def sourceTable (Δ : Language (Fin 2)) :
    (r : Fin Δ.relationCount ⊕ Fin 1) → Finset (Fin (sourceArity Δ r) → Fin 2)
  | .inl r => Δ.table r
  | .inr _ => Finset.univ

def familyArity (Δ : Language (Fin 2)) (r : Fin Δ.relationCount ⊕ Fin 1) : ℕ :=
  Fintype.card (Fin (sourceArity Δ r) × Column D)

noncomputable def familyTable (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (r : Fin Δ.relationCount ⊕ Fin 1) : Finset (Fin (familyArity (D := D) Δ r) → D) := by
  classical
  exact Finset.univ.filter (fun a => a ∈ numberedRelation (W.liftedRelation (sourceTable Δ r)))

noncomputable def language (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2)) : Language D :=
  numberedLanguage finSumFinEquiv (familyArity (D := D) Δ) (familyTable W Δ)

noncomputable def constraint (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (r : Fin Δ.relationCount ⊕ Fin 1) (scope : Fin (sourceArity Δ r) → X) :
    Constraint (language W Δ) (X × Column D) :=
  numberedConstraint finSumFinEquiv (familyArity (D := D) Δ) (familyTable W Δ) r
    (fun j => let p := (Fintype.equivFin (Fin (sourceArity Δ r) × Column D)).symm j
      (scope p.1, p.2))

theorem constraint_satisfied_iff (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (r : Fin Δ.relationCount ⊕ Fin 1) (scope : Fin (sourceArity Δ r) → X)
    (assignment : X × Column D → D) :
    (constraint W Δ r scope).Satisfied assignment ↔
      (fun p : Fin (sourceArity Δ r) × Column D => assignment (scope p.1, p.2)) ∈
        W.liftedRelation (sourceTable Δ r) := by
  classical
  rw [constraint, numberedConstraint_satisfied_iff]
  simp only [familyTable, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((assignment ∘ (fun j =>
      let p := (Fintype.equivFin (Fin (sourceArity Δ r) × Column D)).symm j
      (scope p.1, p.2))) ∘ Fintype.equivFin (Fin (sourceArity Δ r) × Column D)) ∈
        W.liftedRelation (sourceTable Δ r) ↔ _
  have heq : (assignment ∘ (fun j =>
      let p := (Fintype.equivFin (Fin (sourceArity Δ r) × Column D)).symm j
      (scope p.1, p.2))) ∘ Fintype.equivFin _ =
      (fun p : Fin (sourceArity Δ r) × Column D => assignment (scope p.1, p.2)) := by
    funext p
    simp
  rw [heq]

theorem mem_lifted_iff (W : BoundedBooleanCoding C K) {a : ℕ}
    (R : Finset (Fin a → Fin 2)) (values : Fin a × Column D → D) :
    values ∈ W.liftedRelation R ↔
      ∃ rows : Fin a → C.BinaryOperation, (fun j => W.color (rows j)) ∈ R ∧
        ∀ j col, (rows j).val col = values (j, col) := by
  constructor
  · rintro ⟨rows, hrows, heq⟩
    exact ⟨rows, hrows, fun j col => congrFun heq (j, col)⟩
  · rintro ⟨rows, hrows, hvalues⟩
    exact ⟨rows, hrows, funext (fun p => hvalues p.1 p.2)⟩

noncomputable def originalConstraint (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (c : Constraint Δ X) : Constraint (language W Δ) (X × Column D) :=
  constraint W Δ (.inl c.symbol) c.scope

noncomputable def domainConstraint (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (x : X) : Constraint (language W Δ) (X × Column D) :=
  constraint W Δ (.inr 0) (fun _ => x)

theorem original_satisfied_iff (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (c : Constraint Δ X) (assignment : X × Column D → D) :
    (originalConstraint W Δ c).Satisfied assignment ↔
      ∃ rows : Fin (Δ.arity c.symbol) → C.BinaryOperation,
        (fun j => W.color (rows j)) ∈ Δ.table c.symbol ∧
        ∀ j col, (rows j).val col = assignment (c.scope j, col) := by
  rw [originalConstraint, constraint_satisfied_iff, mem_lifted_iff]
  rfl

theorem domain_satisfied_iff (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (x : X) (assignment : X × Column D → D) :
    (domainConstraint W Δ x).Satisfied assignment ↔
      ∃ f : C.BinaryOperation, ∀ col, f.val col = assignment (x, col) := by
  rw [domainConstraint, constraint_satisfied_iff, mem_lifted_iff]
  simp only [sourceArity, sourceTable]
  constructor
  · rintro ⟨rows, _, hrows⟩
    exact ⟨rows 0, hrows 0⟩
  · rintro ⟨f, hf⟩
    exact ⟨fun _ => f, Finset.mem_univ _, fun _ => hf⟩

theorem ppDefinable_language (Γ : Language D)
    (W : BoundedBooleanCoding (OperationClone.languagePolymorphisms Γ) K)
    (Δ : Language (Fin 2))
    (hbound : ∀ r : Fin Δ.relationCount ⊕ Fin 1, (sourceTable Δ r).card ≤ K) :
    ∀ r : Fin (language W Δ).relationCount,
      PPDefinable Γ ((language W Δ).table r : Set (Fin ((language W Δ).arity r) → D)) := by
  classical
  intro r
  let s := finSumFinEquiv.symm r
  have hpp := ppDefinable_numbered_of_invariant Γ (W.liftedRelation (sourceTable Δ s))
    (W.liftedRelation_invariant (sourceTable Δ s) (hbound s))
  convert hpp using 1
  ext a
  simp [language, numberedLanguage, familyTable, s]

end ImpDichotomy.Reduction.BooleanInterpretation

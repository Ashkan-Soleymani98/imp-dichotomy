import ImpDichotomy.Algorithm.NumberedSingletons
import ImpDichotomy.Reduction.EqualityElimination

/-!
# Explicitly numbered equality expansion

The new binary equality relation has number `Γ.relationCount`. All original
names and scopes remain unchanged. This language is used only as an
intermediate in the genuine pp-gadget construction; equality elimination
returns to the original language.
-/

namespace ImpDichotomy.Algorithm.NumberedEqualities

open NumberedSingletons

variable {D X : Type} [Fintype D]

def familyArity (Γ : Language D) : Fin Γ.relationCount ⊕ Fin 1 → ℕ
  | .inl r => Γ.arity r
  | .inr _ => 2

noncomputable def familyTable (Γ : Language D) :
    (r : Fin Γ.relationCount ⊕ Fin 1) → Finset (Fin (familyArity Γ r) → D)
  | .inl r => Γ.table r
  | .inr _ => by
      classical
      exact Finset.univ.filter (fun a : Fin 2 → D => a 0 = a 1)

noncomputable def language (Γ : Language D) : Language D :=
  numberedLanguage finSumFinEquiv (familyArity Γ) (familyTable Γ)

noncomputable def originalConstraint (Γ : Language D) (c : Constraint Γ X) : Constraint (language Γ) X :=
  numberedConstraint finSumFinEquiv (familyArity Γ) (familyTable Γ) (.inl c.symbol) c.scope

noncomputable def equalityConstraint (Γ : Language D) (x y : X) : Constraint (language Γ) X :=
  numberedConstraint finSumFinEquiv (familyArity Γ) (familyTable Γ) (.inr 0) ![x, y]

@[simp] theorem originalConstraint_symbol_val (Γ : Language D) (c : Constraint Γ X) :
    (originalConstraint Γ c).symbol.val = c.symbol.val := rfl

@[simp] theorem equalityConstraint_symbol_val (Γ : Language D) (x y : X) :
    (equalityConstraint Γ x y).symbol.val = Γ.relationCount := by
  change Γ.relationCount + (0 : Fin 1).val = Γ.relationCount
  omega

@[simp] theorem originalConstraint_satisfied_iff (Γ : Language D) (c : Constraint Γ X) (assignment : X → D) :
    (originalConstraint Γ c).Satisfied assignment ↔ c.Satisfied assignment :=
  numberedConstraint_satisfied_iff finSumFinEquiv (familyArity Γ) (familyTable Γ)
    (.inl c.symbol) c.scope assignment

@[simp] theorem equalityConstraint_satisfied_iff (Γ : Language D) (x y : X) (assignment : X → D) :
    (equalityConstraint Γ x y).Satisfied assignment ↔ assignment x = assignment y := by
  rw [equalityConstraint, numberedConstraint_satisfied_iff]
  simp [familyTable]

noncomputable def ofEqualityInstance {Γ : Language D} (P : Reduction.EqualityInstance Γ X) :
    Instance (language Γ) X :=
  ⟨P.problem.constraints.map (originalConstraint Γ) ++
    P.equalities.map (fun edge => equalityConstraint Γ edge.1 edge.2)⟩

theorem ofEqualityInstance_solutions {Γ : Language D} (P : Reduction.EqualityInstance Γ X)
    (assignment : X → D) :
    assignment ∈ (ofEqualityInstance P).Solutions ↔ assignment ∈ P.Solutions := by
  simp only [Instance.Solutions, ofEqualityInstance, List.mem_append, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, or_imp, forall_and,
    originalConstraint_satisfied_iff, equalityConstraint_satisfied_iff,
    Reduction.EqualityInstance.Solutions, Set.mem_setOf_eq]

end ImpDichotomy.Algorithm.NumberedEqualities

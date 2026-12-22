import ImpDichotomy.Reduction.FiniteBooleanEncoding
import ImpDichotomy.Complexity.EqualityTransformCorrectness

/-! # Exact raw scope recipes for the finite-domain one-hot Boolean encoding -/

namespace ImpDichotomy.Complexity.FiniteBooleanBlockMachine

open Reduction Reduction.FiniteBooleanCoding

variable {E : Type} [Fintype E] {k n : ℕ}

noncomputable def recipe (Γ : Language E) (r : Fin Γ.relationCount) : BlockScopeMachine.Recipe :=
  List.ofFn (fun j : Fin (familyArity (k := k) Γ (.inl r)) =>
    let p := (Fintype.equivFin (Fin (Γ.arity r) × Fin k)).symm j
    (p.1.val, p.2.val))

noncomputable def columns (Γ : Language E) : List ℕ :=
  List.ofFn (fun j : Fin (familyArity (k := k) Γ (.inr 0)) =>
    let p := (Fintype.equivFin (Fin 1 × Fin k)).symm j
    p.2.val)

theorem erase_constraint_renamed (Γ : Language E) (enumeration : E ≃ Fin k)
    (r : Fin Γ.relationCount ⊕ Fin 1) (scope : Fin (sourceArity Γ r) → Fin n)
    {N : ℕ} (f : Fin n × Fin k → Fin N) :
    BinaryInput.Unbounded.eraseConstraint ((FiniteBooleanCoding.constraint Γ enumeration r scope).renameVariables f) =
      ((finSumFinEquiv r).val, List.ofFn (fun j : Fin (familyArity (k := k) Γ r) =>
        let p := (Fintype.equivFin (Fin (sourceArity Γ r) × Fin k)).symm j
        (f (scope p.1, p.2)).val)) := by
  simp only [BinaryInput.Unbounded.eraseConstraint, FiniteBooleanCoding.constraint,
    Algorithm.NumberedSingletons.numberedConstraint, Constraint.renameVariables]
  refine Prod.ext rfl ?_
  dsimp only [Function.comp_def]
  exact Algorithm.NumberedSingletons.ofFn_comp_cast
    (congrArg (familyArity (k := k) Γ) (finSumFinEquiv.symm_apply_apply r))
    (fun j : Fin (familyArity (k := k) Γ r) =>
      let p := (Fintype.equivFin (Fin (sourceArity Γ r) × Fin k)).symm j
      (f (scope p.1, p.2)).val)

theorem original_erase (Γ : Language E) (enumeration : E ≃ Fin k)
    (decls : List Unit) (c : Constraint Γ (Fin decls.length)) :
    BlockScopeMachine.constraint (recipe (k := k) Γ) k (BinaryInput.Unbounded.eraseConstraint c) =
      BinaryInput.Unbounded.eraseConstraint
        ((originalConstraint Γ enumeration c).renameVariables (numbering decls)) := by
  unfold BlockScopeMachine.constraint
  rw [show (BinaryInput.Unbounded.eraseConstraint c).1 = c.symbol.val from rfl,
    FiniteDataLookupMachine.lookup_name]
  rw [originalConstraint, erase_constraint_renamed]
  apply Prod.ext
  · rfl
  · unfold recipe
    dsimp only [BinaryInput.Unbounded.eraseConstraint, sourceArity]
    rw [BlockScopeMachine.scope_ofFn (hbound := fun j =>
      ((Fintype.equivFin (Fin (Γ.arity c.symbol) × Fin k)).symm j).1.isLt)]
    apply congrArg List.ofFn
    funext j
    rw [numbering_val]

theorem domain_erase (Γ : Language E) (enumeration : E ≃ Fin k)
    (decls : List Unit) (x : Fin decls.length) :
    BlockScopeMachine.domainConstraint Γ.relationCount k (columns (k := k) Γ) x.val =
      BinaryInput.Unbounded.eraseConstraint
        ((domainConstraint Γ enumeration x).renameVariables (numbering decls)) := by
  rw [domainConstraint, erase_constraint_renamed]
  apply Prod.ext
  · rfl
  · simp only [BlockScopeMachine.domainConstraint, IndexShiftMachine.indices, columns, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    rw [numbering_val]
    rfl

theorem transform_erased (Γ : Language E) (enumeration : E ≃ Fin k)
    {s : ℕ} (q : Input Γ s) :
    BooleanBlockMachine.transform (recipe (k := k) Γ) k (columns (k := k) Γ) (BinaryInput.Unbounded.eraseInput q) =
      BinaryInput.Unbounded.eraseInput (FiniteBooleanCoding.input Γ enumeration q) := by
  have ho : (q.constraints.map BinaryInput.Unbounded.eraseConstraint).map
      (BlockScopeMachine.constraint (recipe (k := k) Γ) k) =
      ((q.constraints.map (originalConstraint Γ enumeration)).map
        (fun c => c.renameVariables (numbering q.declarations))).map BinaryInput.Unbounded.eraseConstraint := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c _
    exact original_erase Γ enumeration q.declarations c
  have hd : (UnitVectorMachine.indices q.declarations).map
      (BlockScopeMachine.domainConstraint Γ.relationCount k (columns (k := k) Γ)) =
      (((List.finRange q.declarations.length).map (domainConstraint Γ enumeration)).map
        (fun c => c.renameVariables (numbering q.declarations))).map BinaryInput.Unbounded.eraseConstraint := by
    rw [EqualityTransformMachine.indices_declarations]
    simp only [EqualityMergeMachine.eraseLabels, List.ofFn_eq_map, List.map_map]
    apply List.map_congr_left
    intro x _
    exact domain_erase Γ enumeration q.declarations x
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [BooleanBlockMachine.transform, BinaryInput.Unbounded.eraseInput, FiniteBooleanCoding.input,
        Instance.renameVariables, liftInstance, List.map_append]
      rw [ho, hd]
      rfl
    · rfl

end ImpDichotomy.Complexity.FiniteBooleanBlockMachine

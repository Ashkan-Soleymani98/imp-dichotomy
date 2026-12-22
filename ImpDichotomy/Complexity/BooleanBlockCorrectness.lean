import ImpDichotomy.Reduction.NumberedBooleanLift
import ImpDichotomy.Complexity.EqualityTransformCorrectness

/-! # Exact scope recipes of the Boolean column-block interpretation -/

namespace ImpDichotomy.Complexity.BooleanBlockMachine

open Algebra Reduction Reduction.BooleanInterpretation

variable {D : Type} [Fintype D] {C : OperationClone D} {K n : ℕ}

noncomputable def recipe (Δ : Language (Fin 2)) (r : Fin Δ.relationCount) : BlockScopeMachine.Recipe :=
  List.ofFn (fun j : Fin (familyArity (D := D) Δ (.inl r)) =>
    let p := (Fintype.equivFin (Fin (Δ.arity r) × Column D)).symm j
    (p.1.val, (Fintype.equivFin (Column D) p.2).val))

noncomputable def columns (Δ : Language (Fin 2)) : List ℕ :=
  List.ofFn (fun j : Fin (familyArity (D := D) Δ (.inr 0)) =>
    let p := (Fintype.equivFin (Fin 1 × Column D)).symm j
    (Fintype.equivFin (Column D) p.2).val)

theorem erase_constraint_renamed (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (r : Fin Δ.relationCount ⊕ Fin 1) (scope : Fin (sourceArity Δ r) → Fin n)
    {N : ℕ} (f : Fin n × Column D → Fin N) :
    BinaryInput.Unbounded.eraseConstraint ((BooleanInterpretation.constraint W Δ r scope).renameVariables f) =
      ((finSumFinEquiv r).val, List.ofFn (fun j : Fin (familyArity (D := D) Δ r) =>
        let p := (Fintype.equivFin (Fin (sourceArity Δ r) × Column D)).symm j
        (f (scope p.1, p.2)).val)) := by
  simp only [BinaryInput.Unbounded.eraseConstraint, BooleanInterpretation.constraint,
    Algorithm.NumberedSingletons.numberedConstraint, Constraint.renameVariables]
  refine Prod.ext rfl ?_
  dsimp only [Function.comp_def]
  exact Algorithm.NumberedSingletons.ofFn_comp_cast
    (congrArg (familyArity (D := D) Δ) (finSumFinEquiv.symm_apply_apply r))
    (fun j : Fin (familyArity (D := D) Δ r) =>
      let p := (Fintype.equivFin (Fin (sourceArity Δ r) × Column D)).symm j
      (f (scope p.1, p.2)).val)

theorem original_erase (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (decls : List Unit) (c : Constraint Δ (Fin decls.length)) :
    BlockScopeMachine.constraint (recipe (D := D) Δ) (dimension D) (BinaryInput.Unbounded.eraseConstraint c) =
      BinaryInput.Unbounded.eraseConstraint
        ((originalConstraint W Δ c).renameVariables (numbering decls)) := by
  unfold BlockScopeMachine.constraint
  rw [show (BinaryInput.Unbounded.eraseConstraint c).1 = c.symbol.val from rfl,
    FiniteDataLookupMachine.lookup_name]
  rw [originalConstraint, erase_constraint_renamed]
  apply Prod.ext
  · rfl
  · unfold recipe
    dsimp only [BinaryInput.Unbounded.eraseConstraint, sourceArity]
    rw [BlockScopeMachine.scope_ofFn (hbound := fun j =>
      ((Fintype.equivFin (Fin (Δ.arity c.symbol) × Column D)).symm j).1.isLt)]
    apply congrArg List.ofFn
    funext j
    rw [numbering_val]

theorem domain_erase (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (decls : List Unit) (x : Fin decls.length) :
    BlockScopeMachine.domainConstraint Δ.relationCount (dimension D) (columns (D := D) Δ) x.val =
      BinaryInput.Unbounded.eraseConstraint
        ((domainConstraint W Δ x).renameVariables (numbering decls)) := by
  rw [domainConstraint, erase_constraint_renamed]
  apply Prod.ext
  · change Δ.relationCount = Δ.relationCount + (0 : Fin 1).val
    rfl
  · simp only [BlockScopeMachine.domainConstraint, IndexShiftMachine.indices, columns, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    rw [numbering_val]
    rfl

theorem transform_erased (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    {s : ℕ} (q : Input Δ s) :
    transform (recipe (D := D) Δ) (dimension D) (columns (D := D) Δ) (BinaryInput.Unbounded.eraseInput q) =
      BinaryInput.Unbounded.eraseInput (BooleanInterpretation.input W Δ q) := by
  have ho : (q.constraints.map BinaryInput.Unbounded.eraseConstraint).map
      (BlockScopeMachine.constraint (recipe (D := D) Δ) (dimension D)) =
      ((q.constraints.map (originalConstraint W Δ)).map
        (fun c => c.renameVariables (numbering q.declarations))).map BinaryInput.Unbounded.eraseConstraint := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c _
    exact original_erase W Δ q.declarations c
  have hd : (UnitVectorMachine.indices q.declarations).map
      (BlockScopeMachine.domainConstraint Δ.relationCount (dimension D) (columns (D := D) Δ)) =
      (((List.finRange q.declarations.length).map (domainConstraint W Δ)).map
        (fun c => c.renameVariables (numbering q.declarations))).map BinaryInput.Unbounded.eraseConstraint := by
    rw [EqualityTransformMachine.indices_declarations]
    simp only [EqualityMergeMachine.eraseLabels, List.ofFn_eq_map, List.map_map]
    apply List.map_congr_left
    intro x _
    exact domain_erase W Δ q.declarations x
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [transform, BinaryInput.Unbounded.eraseInput, BooleanInterpretation.input,
        Instance.renameVariables, orderedLift, List.map_append]
      rw [ho, hd]
      rfl
    · rfl

end ImpDichotomy.Complexity.BooleanBlockMachine

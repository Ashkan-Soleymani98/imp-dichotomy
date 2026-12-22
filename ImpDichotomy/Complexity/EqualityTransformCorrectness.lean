import ImpDichotomy.Complexity.MachineEqualityTransform
import ImpDichotomy.Reduction.EqualitySource

/-! # Exact raw-byte data agreement for equality elimination -/

namespace ImpDichotomy.Complexity.EqualityTransformMachine

open Algorithm.NumberedEqualities Reduction

variable {D : Type} [Fintype D] {Γ : Language D} {n : ℕ}

theorem symbol_val_left {X : Type} (c : Constraint (language Γ) X)
    (r : Fin Γ.relationCount) (h : finSumFinEquiv.symm c.symbol = Sum.inl r) : c.symbol.val = r.val := by
  have heq := congrArg (fun j : Fin Γ.relationCount ⊕ Fin 1 => finSumFinEquiv j) h
  simpa only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] using congrArg Fin.val heq

theorem symbol_val_right {X : Type} (c : Constraint (language Γ) X)
    (i : Fin 1) (h : finSumFinEquiv.symm c.symbol = Sum.inr i) : c.symbol.val = Γ.relationCount := by
  have heq := congrArg (fun j : Fin Γ.relationCount ⊕ Fin 1 => finSumFinEquiv j) h
  have hv : c.symbol.val = Γ.relationCount + i.val := by
    simpa only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] using congrArg Fin.val heq
  have hi := i.isLt
  omega

theorem erase_parts (c : Constraint (language Γ) (Fin n)) :
    ((EqualitySource.parts c).1.map BinaryInput.Unbounded.eraseConstraint,
      (EqualitySource.parts c).2.map (fun edge => (edge.1.val, edge.2.val))) =
      (SingletonSplitMachine.originals Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c),
        edges Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c)) := by
  unfold EqualitySource.parts
  split
  next r h =>
    have hv := symbol_val_left c r h
    have hflag : SingletonSplitMachine.isOriginal Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c) = true := by
      simp only [SingletonSplitMachine.isOriginal, BinaryInput.Unbounded.eraseConstraint, hv, decide_eq_true_eq]
      exact r.isLt
    have hs := Algorithm.NumberedSingletons.ofFn_comp_cast
      (congrArg (familyArity Γ) h.symm) (fun j => (c.scope j).val)
    simp only [SingletonSplitMachine.originals, edges, hflag, if_true, List.map_cons, List.map_nil]
    exact congrArg (fun data : BinaryInput.Unbounded.ConstraintData => ([data], [])) (Prod.ext hv.symm hs)
  next i h =>
    have hv := symbol_val_right c i h
    have hflag : SingletonSplitMachine.isOriginal Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c) = false := by
      simp only [SingletonSplitMachine.isOriginal, BinaryInput.Unbounded.eraseConstraint, hv, decide_eq_false_iff_not]
      omega
    let x : Fin n := c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) (0 : Fin 2))
    let y : Fin n := c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) (1 : Fin 2))
    have hs : List.ofFn (fun j => (c.scope j).val) = [x.val, y.val] := by
      have heq := Algorithm.NumberedSingletons.ofFn_comp_cast
        (congrArg (familyArity Γ) h.symm) (fun j => (c.scope j).val)
      apply heq.symm.trans
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    simp only [SingletonSplitMachine.originals, edges, hflag, Bool.false_eq_true, if_false,
      List.map_cons, List.map_nil]
    have he : edge (BinaryInput.Unbounded.eraseConstraint c) = (x.val, y.val) := by
      exact Prod.ext (congrArg (fun indices : List ℕ => indices[0]?.getD 0) hs)
        (congrArg (fun indices : List ℕ => indices[1]?.getD 0) hs)
    exact congrArg (fun pair : ℕ × ℕ => ([], [pair])) he.symm

theorem constraint_erase_rename (c : Constraint Γ (Fin n)) (labels : Fin n → Fin n) :
    constraint (BinaryInput.Unbounded.eraseConstraint c, EqualityMergeMachine.eraseLabels labels) =
      BinaryInput.Unbounded.eraseConstraint (c.renameVariables labels) := by
  apply Prod.ext
  · rfl
  · simp only [constraint, scope, BinaryInput.Unbounded.eraseConstraint, Constraint.renameVariables,
      List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact EqualityMergeMachine.read_eraseLabels labels (c.scope j)

theorem indices_declarations (declarations : List Unit) : UnitVectorMachine.indices declarations =
    EqualityMergeMachine.eraseLabels (id : Fin declarations.length → Fin declarations.length) := by
  have hdecl : declarations = List.replicate declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have h := EqualityMergeMachine.indices_replicate declarations.length
  rw [← hdecl] at h
  exact h

theorem transform_erased {s : ℕ} (q : Input (language Γ) s) :
    transform Γ.relationCount (BinaryInput.Unbounded.eraseInput q) =
      BinaryInput.Unbounded.eraseInput (EqualitySource.eliminateInput q) := by
  have ho : (q.constraints.map BinaryInput.Unbounded.eraseConstraint).flatMap (SingletonSplitMachine.originals Γ.relationCount) =
      (EqualitySource.originalConstraints q.constraints).map BinaryInput.Unbounded.eraseConstraint := by
    simp only [List.flatMap_map, EqualitySource.originalConstraints, List.map_flatMap]
    apply List.flatMap_congr
    intro c _
    exact (congrArg Prod.fst (erase_parts c)).symm
  have he : (q.constraints.map BinaryInput.Unbounded.eraseConstraint).flatMap (edges Γ.relationCount) =
      EqualityMergeMachine.eraseEdges (EqualitySource.edges q.constraints) := by
    simp only [List.flatMap_map, EqualitySource.edges, EqualityMergeMachine.eraseEdges, List.map_flatMap]
    apply List.flatMap_congr
    intro c _
    exact (congrArg Prod.snd (erase_parts c)).symm
  let labels := Reduction.mergeEqualities (EqualitySource.edges q.constraints) id
  have hl : EqualityMergeMachine.labels
      (q.declarations, (q.constraints.map BinaryInput.Unbounded.eraseConstraint).flatMap (edges Γ.relationCount)) =
      EqualityMergeMachine.eraseLabels labels := by
    rw [he]
    change EqualityMergeMachine.run _ (UnitVectorMachine.indices q.declarations) = _
    rw [indices_declarations, EqualityMergeMachine.run_eraseLabels]
  have hc : constraints ((EqualitySource.originalConstraints q.constraints).map BinaryInput.Unbounded.eraseConstraint,
      EqualityMergeMachine.eraseLabels labels) =
      ((EqualitySource.originalConstraints q.constraints).map (fun c => c.renameVariables labels)).map
        BinaryInput.Unbounded.eraseConstraint := by
    simp only [constraints, List.map_map]
    apply List.map_congr_left
    intro c _
    exact constraint_erase_rename c labels
  simp only [transform, BinaryInput.Unbounded.eraseInput, EqualitySource.eliminateInput,
    EqualitySource.splitInstance, EqualityInstance.eliminate, Instance.renameVariables, List.map_nil]
  exact Prod.ext rfl (Prod.ext (by rw [ho, hl]; exact hc) rfl)

end ImpDichotomy.Complexity.EqualityTransformMachine

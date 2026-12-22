import ImpDichotomy.Complexity.MachineSingletonSplit
import ImpDichotomy.Reduction.SingletonSource

/-! # Exact raw erasure of singleton-source decomposition -/

namespace ImpDichotomy.Complexity.SingletonSplitMachine

open Algorithm.NumberedConstants Reduction

variable {D : Type} [Fintype D] {Γ : Language D} {b n : ℕ}

theorem symbol_val_left (values : Fin b → D) {X : Type} (c : Constraint (language Γ values) X)
    (r : Fin Γ.relationCount) (h : finSumFinEquiv.symm c.symbol = Sum.inl r) : c.symbol.val = r.val := by
  have heq := congrArg (fun j : Fin Γ.relationCount ⊕ Fin b => finSumFinEquiv j) h
  simpa only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] using congrArg Fin.val heq

theorem symbol_val_right (values : Fin b → D) {X : Type} (c : Constraint (language Γ values) X)
    (i : Fin b) (h : finSumFinEquiv.symm c.symbol = Sum.inr i) : c.symbol.val = Γ.relationCount + i.val := by
  have heq := congrArg (fun j : Fin Γ.relationCount ⊕ Fin b => finSumFinEquiv j) h
  simpa only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] using congrArg Fin.val heq

theorem erase_parts (values : Fin b → D) (default : D) (c : Constraint (language Γ values) (Fin n)) :
    ((SingletonSource.parts values c).1.map BinaryInput.Unbounded.eraseConstraint,
      (SingletonSource.parts values c).2.map (fun pin => (pin.1.val, pin.2))) =
      (originals Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c),
        pins Γ.relationCount values default (BinaryInput.Unbounded.eraseConstraint c)) := by
  unfold SingletonSource.parts
  split
  next r h =>
    have hv := symbol_val_left values c r h
    have hflag : isOriginal Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c) = true := by
      simp only [isOriginal, BinaryInput.Unbounded.eraseConstraint, hv, decide_eq_true_eq]
      exact r.isLt
    have hs := Algorithm.NumberedSingletons.ofFn_comp_cast
      (congrArg (familyArity Γ) h.symm) (fun j => (c.scope j).val)
    simp only [originals, pins, hflag, if_true, List.map_cons, List.map_nil]
    exact congrArg (fun data : BinaryInput.Unbounded.ConstraintData => ([data], [])) (Prod.ext hv.symm hs)
  next i h =>
    have hv := symbol_val_right values c i h
    have hflag : isOriginal Γ.relationCount (BinaryInput.Unbounded.eraseConstraint c) = false := by
      simp only [isOriginal, BinaryInput.Unbounded.eraseConstraint, hv, decide_eq_false_iff_not]
      omega
    let x : Fin n := c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) (0 : Fin 1))
    have hs : List.ofFn (fun j => (c.scope j).val) = [x.val] := by
      have heq := Algorithm.NumberedSingletons.ofFn_comp_cast
        (congrArg (familyArity Γ) h.symm) (fun j => (c.scope j).val)
      apply heq.symm.trans
      change List.ofFn (fun j : Fin 1 => _) = [x.val]
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    simp only [originals, pins, hflag, Bool.false_eq_true, if_false,
      List.map_cons, List.map_nil]
    have ht : ConstantTagMachine.lookup Γ.relationCount values c.symbol.val = some (values i) := by
      simpa only [hv] using ConstantTagMachine.lookup_tag Γ.relationCount values i
    have hp : pin Γ.relationCount values default (BinaryInput.Unbounded.eraseConstraint c) = (x.val, values i) := by
      have hh := congrArg (fun indices : List ℕ => indices[0]?.getD 0) hs
      refine Prod.ext ?_ ?_
      · exact hh
      · change (ConstantTagMachine.lookup Γ.relationCount values c.symbol.val).getD default = values i
        rw [ht]
        rfl
    exact congrArg (fun p : ℕ × D => ([], [p])) hp.symm

theorem extract_erased (values : Fin b → D) (default : D) {s : ℕ} (q : Input (language Γ values) s) :
    extract Γ.relationCount values default (BinaryInput.Unbounded.eraseInput q) =
      (BinaryInput.Unbounded.eraseInput (SingletonSource.baseInput values q),
        (SingletonSource.pins values q.constraints).map (fun pin => (pin.1.val, pin.2))) := by
  have ho : (q.constraints.map BinaryInput.Unbounded.eraseConstraint).flatMap (originals Γ.relationCount) =
      (SingletonSource.originalConstraints values q.constraints).map BinaryInput.Unbounded.eraseConstraint := by
    simp only [List.flatMap_map, SingletonSource.originalConstraints, List.map_flatMap]
    apply List.flatMap_congr
    intro c _
    exact (congrArg Prod.fst (erase_parts values default c)).symm
  have hp : (q.constraints.map BinaryInput.Unbounded.eraseConstraint).flatMap (pins Γ.relationCount values default) =
      (SingletonSource.pins values q.constraints).map (fun pin => (pin.1.val, pin.2)) := by
    simp only [List.flatMap_map, SingletonSource.pins, List.map_flatMap]
    apply List.flatMap_congr
    intro c _
    exact (congrArg Prod.snd (erase_parts values default c)).symm
  simp only [extract, BinaryInput.Unbounded.eraseInput, SingletonSource.baseInput, List.map_nil]
  exact Prod.ext (Prod.ext rfl (Prod.ext ho rfl)) hp

end ImpDichotomy.Complexity.SingletonSplitMachine

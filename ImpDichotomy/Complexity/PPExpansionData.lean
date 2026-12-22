import ImpDichotomy.Complexity.MachinePPExpansion
import ImpDichotomy.Reduction.NumberedPPSubstitution

/-! # Exact fixed pp tables and consecutive fresh-block positions -/

namespace ImpDichotomy.Complexity.PPExpansionMachine

open Reduction Reduction.PPSubstitution

variable {D X : Type} [Fintype D] {Γ Δ : Language D}

def presentationBlock {m : ℕ} (P : PPPresentation Γ m) : Block :=
  (List.replicate P.variableCount (),
    (P.problem.constraints.map BinaryInput.Unbounded.eraseConstraint, List.ofFn (fun j => (P.free j).val)))

def gadgetTable (gadgets : Gadgets Γ Δ) : Fin Δ.relationCount → Block :=
  fun r => presentationBlock (gadgets r)

theorem extra_erase {n : ℕ} (gadgets : Gadgets Γ Δ) (c : Constraint Δ (Fin n)) :
    extra (gadgetTable gadgets) (BinaryInput.Unbounded.eraseConstraint c) =
      List.replicate (gadgets c.symbol).variableCount () := by
  change (block (gadgetTable gadgets) c.symbol.val).1 = _
  rw [block_name]
  rfl

theorem extras_erase {n : ℕ} (gadgets : Gadgets Γ Δ) (cs : List (Constraint Δ (Fin n))) :
    extraDeclarations (gadgetTable gadgets) (cs.map BinaryInput.Unbounded.eraseConstraint) =
      cs.flatMap (fun c => List.replicate (gadgets c.symbol).variableCount ()) := by
  simp only [extraDeclarations, List.flatMap_map]
  apply List.flatMap_congr
  intro c _
  exact extra_erase gadgets c

theorem take_eq_ofFn_get {A : Type} (xs : List A) (i : ℕ) (hi : i ≤ xs.length) :
    xs.take i = List.ofFn (fun j : Fin i => xs.get ⟨j.val, lt_of_lt_of_le j.isLt hi⟩) := by
  apply List.ext_getElem (by simp [Nat.min_eq_left hi])
  intro j hj hj'
  simp [List.get_eq_getElem]

theorem offset_erase (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s)
    (i : Fin q.constraints.length) :
    offset (gadgetTable gadgets) (i.val,
      (q.declarations.length, q.constraints.map BinaryInput.Unbounded.eraseConstraint)) =
      q.declarations.length +
        ∑ j : Fin i.val, (gadgets (q.constraints.get (Fin.castLE i.isLt.le j)).symbol).variableCount := by
  unfold offset
  rw [← List.map_take, extras_erase]
  simp only [List.length_flatMap, List.length_replicate]
  rw [take_eq_ofFn_get q.constraints i.val i.isLt.le, List.map_ofFn, Fin.sum_ofFn]
  rfl

theorem erase_original_renamed (c : Constraint Γ X) {n : ℕ} (f : X → Fin n) :
    BinaryInput.Unbounded.eraseConstraint
      ((Algorithm.NumberedEqualities.originalConstraint Γ c).renameVariables f) =
      BinaryInput.Unbounded.eraseConstraint (c.renameVariables f) := by
  simp only [BinaryInput.Unbounded.eraseConstraint, Algorithm.NumberedEqualities.originalConstraint,
    Algorithm.NumberedSingletons.numberedConstraint, Constraint.renameVariables, finSumFinEquiv_apply_left]
  refine Prod.ext rfl ?_
  exact Algorithm.NumberedSingletons.ofFn_comp_cast _ (fun j => (f (c.scope j)).val)

theorem erase_equality_renamed {n : ℕ} (x y : X) (f : X → Fin n) :
    BinaryInput.Unbounded.eraseConstraint
      ((Algorithm.NumberedEqualities.equalityConstraint Γ x y).renameVariables f) =
      (Γ.relationCount, [(f x).val, (f y).val]) := by
  simp [BinaryInput.Unbounded.eraseConstraint, Algorithm.NumberedEqualities.equalityConstraint,
    Algorithm.NumberedSingletons.numberedConstraint, Constraint.renameVariables,
    Algorithm.NumberedEqualities.language, Algorithm.NumberedSingletons.numberedLanguage,
    Algorithm.NumberedEqualities.familyArity]

theorem shifted_copy_constraint (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s)
    (i : Fin q.constraints.length)
    (c : Constraint Γ (Fin (gadgets (q.constraints.get i).symbol).variableCount)) :
    IndexShiftMachine.constraint
      (BinaryInput.Unbounded.eraseConstraint c,
        offset (gadgetTable gadgets) (i.val,
          (q.declarations.length, q.constraints.map BinaryInput.Unbounded.eraseConstraint))) =
      BinaryInput.Unbounded.eraseConstraint
        ((c.renameVariables (copyVariable gadgets q.instance i)).renameVariables (numbering gadgets q)) := by
  apply Prod.ext
  · rfl
  · simp only [IndexShiftMachine.constraint, IndexShiftMachine.indices, BinaryInput.Unbounded.eraseConstraint,
      Constraint.renameVariables, List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext j
    rw [offset_erase, numbering_copy]

end ImpDichotomy.Complexity.PPExpansionMachine

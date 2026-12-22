import ImpDichotomy.Complexity.PPExpansionData

/-! # Exact bytes of the proved pp substitution

Each emitted block has the exact numbered scopes of the semantic
fresh-copy construction. Per-copy atom order is retained by the writer.
-/

namespace ImpDichotomy.Complexity.PPExpansionMachine

open Reduction Reduction.PPSubstitution Algorithm.NumberedEqualities

variable {D : Type} [Fintype D] {Γ Δ : Language D}

theorem copy_erase (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s)
    (i : Fin q.constraints.length) :
    copy (gadgetTable gadgets) Γ.relationCount
      (BinaryInput.Unbounded.eraseConstraint (q.constraints.get i),
        offset (gadgetTable gadgets) (i.val,
          (q.declarations.length, q.constraints.map BinaryInput.Unbounded.eraseConstraint))) =
      ((ofEqualityInstance (copyEqualityInstance gadgets q.instance i)).constraints.map
        (fun c => c.renameVariables (numbering gadgets q))).map BinaryInput.Unbounded.eraseConstraint := by
  have hchildren :
      IndexShiftMachine.constraints
        ((gadgets (q.constraints.get i).symbol).problem.constraints.map BinaryInput.Unbounded.eraseConstraint,
          offset (gadgetTable gadgets) (i.val,
            (q.declarations.length, q.constraints.map BinaryInput.Unbounded.eraseConstraint))) =
        (((copyConstraints gadgets q.instance i).map (originalConstraint Γ)).map
          (fun c => c.renameVariables (numbering gadgets q))).map BinaryInput.Unbounded.eraseConstraint := by
    simp only [IndexShiftMachine.constraints, copyConstraints, Instance.renameVariables, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_def]
    rw [erase_original_renamed]
    exact shifted_copy_constraint gadgets q i c
  have hedges :
      boundary Γ.relationCount
        (List.ofFn (fun j => ((gadgets (q.constraints.get i).symbol).free j).val),
          (List.ofFn (fun j => ((q.constraints.get i).scope j).val),
            offset (gadgetTable gadgets) (i.val,
              (q.declarations.length, q.constraints.map BinaryInput.Unbounded.eraseConstraint)))) =
        (((boundaryEdges gadgets q.instance i).map (fun edge => equalityConstraint Γ edge.1 edge.2)).map
          (fun c => c.renameVariables (numbering gadgets q))).map BinaryInput.Unbounded.eraseConstraint := by
    rw [boundary_ofFn]
    simp only [boundaryEdges, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_def]
    rw [erase_equality_renamed, numbering_original, numbering_copy, offset_erase]
    rfl
  unfold copy
  rw [show (BinaryInput.Unbounded.eraseConstraint (q.constraints.get i)).1 =
    (q.constraints.get i).symbol.val from rfl, block_name]
  exact (congrArg₂ List.append hchildren hedges).trans (by
    simp only [ofEqualityInstance, copyEqualityInstance, List.map_append]
    rfl)

theorem constraints_erase (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s) :
    expandedConstraints (gadgetTable gadgets) Γ.relationCount
      (q.constraints.map BinaryInput.Unbounded.eraseConstraint, q.declarations.length) =
      (((interleaved gadgets q.instance).renameVariables (numbering gadgets q)).constraints.map
        BinaryInput.Unbounded.eraseConstraint) := by
  let raw := q.constraints.map BinaryInput.Unbounded.eraseConstraint
  have hraw : List.ofFn (fun i : Fin q.constraints.length =>
      BinaryInput.Unbounded.eraseConstraint (q.constraints.get i)) = raw := by
    rw [List.ofFn_eq_map]
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map BinaryInput.Unbounded.eraseConstraint) (List.finRange_map_get q.constraints)
  have hm := mapFrom_ofFn (indexedCopy (gadgetTable gadgets) Γ.relationCount)
    (q.declarations.length, raw) 0
    (fun i : Fin q.constraints.length => BinaryInput.Unbounded.eraseConstraint (q.constraints.get i))
  rw [hraw] at hm
  simp only [Nat.zero_add] at hm
  change (IndexedContextMapMachine.mapFrom _ _ 0 raw).flatten = _
  rw [hm, List.ofFn_eq_map, ← List.flatMap_def]
  simp only [interleaved, Instance.renameVariables, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact copy_erase gadgets q i

theorem transform_erased (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s) :
    transform (gadgetTable gadgets) Γ.relationCount (BinaryInput.Unbounded.eraseInput q) =
      BinaryInput.Unbounded.eraseInput (input gadgets q) := by
  apply Prod.ext
  · change q.declarations ++ extraDeclarations (gadgetTable gadgets)
      (q.constraints.map BinaryInput.Unbounded.eraseConstraint) = declarations gadgets q
    rw [extras_erase]
    rfl
  · apply Prod.ext
    · exact constraints_erase gadgets q
    · rfl

end ImpDichotomy.Complexity.PPExpansionMachine

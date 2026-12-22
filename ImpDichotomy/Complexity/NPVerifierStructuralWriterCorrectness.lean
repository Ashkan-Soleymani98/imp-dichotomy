import ImpDichotomy.Complexity.NPVerifierRecipeCorrectness

/-! # Exact agreement of the compiled structural tableau constraints -/

namespace ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes

open Turing Computability TM2Micro FixedNatExpressionMachine
open scoped Classical

noncomputable def eraseNumbered (tm : FinTM2) (H T : ℕ) (P : Instance (TableauCSP.language tm) (TableauCSP.Var H T)) :
    List BinaryInput.Unbounded.ConstraintData :=
  (P.renameVariables (numbering H T)).constraints.map BinaryInput.Unbounded.eraseConstraint

theorem eraseNumbered_append (tm : FinTM2) (H T : ℕ)
    (P Q : Instance (TableauCSP.language tm) (TableauCSP.Var H T)) :
    eraseNumbered tm H T (P.append Q) = eraseNumbered tm H T P ++ eraseNumbered tm H T Q := by
  simp [eraseNumbered,Instance.renameVariables,Instance.append]

theorem erase_family (tm : FinTM2) (H T : ℕ) {n : ℕ}
    (cs : Fin n → Constraint (TableauCSP.language tm) (TableauCSP.Var H T))
    (g : ℕ → BinaryInput.Unbounded.ConstraintData)
    (h : ∀ i, BinaryInput.Unbounded.eraseConstraint ((cs i).renameVariables (numbering H T)) = g i.val) :
    eraseNumbered tm H T (TableauCSP.family cs) = (List.range n).map g := by
  simp only [eraseNumbered,TableauCSP.family,Instance.renameVariables,List.map_map,List.map_ofFn]
  exact ofFn_eq_range_map _ g h

theorem erase_grid (tm : FinTM2) (H T : ℕ) {n m : ℕ}
    (cs : Fin n → Fin m → Constraint (TableauCSP.language tm) (TableauCSP.Var H T))
    (g : ℕ → ℕ → BinaryInput.Unbounded.ConstraintData)
    (h : ∀ i j, BinaryInput.Unbounded.eraseConstraint ((cs i j).renameVariables (numbering H T)) = g i.val j.val) :
    eraseNumbered tm H T (TableauCSP.grid cs) = (List.range n).flatMap
      (fun i => (List.range m).map (g i)) := by
  simp only [eraseNumbered,TableauCSP.grid,Instance.renameVariables,List.map_map,List.map_flatMap,List.map_ofFn]
  exact grid_eq_range_maps _ g h

theorem control_family_exact (tm : FinTM2) (x : Bits) (q H T : ℕ) :
    eraseNumbered tm H T (TableauCSP.family
      (fun t : Fin (T+1) => TableauCSP.atom tm .control ![TableauCSP.stateVar t])) =
    (List.range (T+1)).map (fun t => constraint (controlName tm) controlScope (t::context x q H T)) := by
  apply erase_family
  intro t
  rw [erase_renamed_atom]
  simp [constraint,scope,controlName,controlScope,c,v,Expr.eval]

theorem column_grid_exact (tm : FinTM2) (x : Bits) (q H T : ℕ) :
    eraseNumbered tm H T (TableauCSP.grid
      (fun (t : Fin (T+1)) (i : Fin (H+1)) => TableauCSP.atom tm .column ![TableauCSP.columnVar t i])) =
    (List.range (T+1)).flatMap (fun t => (List.range (H+1)).map
      (fun i => constraint (columnName tm) columnScope (i::t::context x q H T))) := by
  apply erase_grid
  intro t i
  rw [erase_renamed_atom]
  simp [constraint,scope,columnName,columnScope,column,c,add,mul,v,Expr.eval,context,Nat.add_assoc]

theorem state_family_exact (tm : FinTM2) (x : Bits) (q H T : ℕ) :
    eraseNumbered tm H T (TableauCSP.family (fun t : Fin T => TableauCSP.atom tm .stateStep
      ![TableauCSP.stateVar t.castSucc,TableauCSP.columnVar t.castSucc 0,TableauCSP.stateVar t.succ])) =
    (List.range T).map (fun t => constraint (stateName tm) stateScope (t::context x q H T)) := by
  apply erase_family
  intro t
  rw [erase_renamed_atom]
  simp [constraint,scope,stateName,stateScope,column,c,add,mul,v,Expr.eval,context,Nat.add_assoc]

theorem cell_grid_exact (tm : FinTM2) (x : Bits) (q H T : ℕ) :
    eraseNumbered tm H T (TableauCSP.grid (fun (t : Fin T) (i : Fin H) =>
      TableauCSP.atom tm (.cellStep (decide (i.val=0)))
        ![TableauCSP.stateVar t.castSucc,TableauCSP.columnVar t.castSucc ⟨i.val-1,by omega⟩,
          TableauCSP.columnVar t.castSucc i.castSucc,TableauCSP.columnVar t.castSucc ⟨i.val+1,by omega⟩,
          TableauCSP.columnVar t.succ i.castSucc])) =
    (List.range T).flatMap (fun t => (List.range H).map
      (fun i => constraint (cellName tm) cellScope (i::t::context x q H T))) := by
  apply erase_grid
  intro t i
  rw [erase_renamed_atom]
  simp only [constraint,cellName_eval]
  simp [scope,cellScope,column,c,add,mul,sub,v,Expr.eval,context,Nat.add_assoc]

theorem boundary_family_exact (tm : FinTM2) (x : Bits) (q H T : ℕ) :
    eraseNumbered tm H T (TableauCSP.family
      (fun t : Fin (T+1) => TableauCSP.atom tm .blank ![TableauCSP.columnVar t (Fin.last H)])) =
    (List.range (T+1)).map (fun t => constraint (blankName tm) boundaryScope (t::context x q H T)) := by
  apply erase_family
  intro t
  rw [erase_renamed_atom]
  simp [constraint,scope,blankName,boundaryScope,column,c,add,mul,v,Expr.eval,context,Nat.add_assoc]

end ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes

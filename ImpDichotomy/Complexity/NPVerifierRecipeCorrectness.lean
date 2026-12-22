import ImpDichotomy.Complexity.NPVerifierWriter

/-! # Exact arithmetic and name interpretation of verifier tableau recipes -/

namespace ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes

open Turing Computability TM2Micro FixedNatExpressionMachine
open scoped Classical

variable {verify : Bits × Bits → Bool}

theorem allowedName_eval (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H T : ℕ) (i : Fin (H+1)) :
    (allowedName ht).eval (i.val::context x q H T) =
      name ht.tm (.unary (TableauCSP.columnSet ht.tm (allowedColumns ht x q H i))) := by
  have h0 : (i.val::context x q H T)[0]? = some i.val := rfl
  have h1 : (i.val::context x q H T)[1]? = some x.length := rfl
  have h2 : (i.val::context x q H T)[2]? = some q := rfl
  simp only [allowedName,v,c,add,Expr.eval,h0,h1,h2,Option.getD_some]
  by_cases hi : i.val < x.length
  · have hget : (i.val::context x q H T)[5+i.val]? =
        some (if x.get ⟨i.val,hi⟩ then 1 else 0) := by
      rw [show 5+i.val=i.val+5 by omega]
      simp [context,hi,List.get_eq_getElem]
    rw [if_pos hi,hget]
    cases hb : x.get ⟨i.val,hi⟩ <;>
      simp [unaryColumnName,c,Expr.eval,allowedColumns,hi,List.get_eq_getElem] at hb ⊢
    all_goals rw [hb]
  · rw [if_neg hi]
    by_cases heq : i.val=x.length
    · have hlt : i.val<x.length+1 := by omega
      simp [c,Expr.eval,allowedColumns,hi,heq,hlt,unaryColumnName]
    · have hnot : ¬i.val<x.length+1 := by omega
      simp only [if_neg hnot,unaryColumnName,c,Expr.eval,allowedColumns,dif_neg hi,if_neg heq]
      split_ifs <;> rfl

theorem cellName_eval (tm : FinTM2) (x : Bits) (q H T row col : ℕ) :
    (cellName tm).eval (col::row::context x q H T) =
      name tm (.cellStep (decide (col=0))) := by
  by_cases h : col=0
  · subst col; simp [cellName,v,c,Expr.eval]
  · have hnot : ¬col<1 := by omega
    simp [cellName,v,c,Expr.eval,h,hnot]

theorem ofFn_eq_range_map {A : Type} {n : ℕ} (f : Fin n → A) (g : ℕ → A)
    (h : ∀ i, f i = g i.val) : List.ofFn f = (List.range n).map g := by
  rw [List.ofFn_eq_map,← List.map_coe_finRange]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  exact h i

theorem grid_eq_range_maps {A : Type} {n m : ℕ} (f : Fin n → Fin m → A) (g : ℕ → ℕ → A)
    (h : ∀ i j, f i j = g i.val j.val) :
    (List.finRange n).flatMap (fun i => List.ofFn (f i)) =
      (List.range n).flatMap (fun i => (List.range m).map (g i)) := by
  rw [← List.map_coe_finRange (n := n),List.flatMap_map]
  apply congrArg (fun f => (List.finRange n).flatMap f)
  funext i
  exact ofFn_eq_range_map (f i) (g i.val) (h i)

end ImpDichotomy.Complexity.NPVerifierTableau.RawRecipes

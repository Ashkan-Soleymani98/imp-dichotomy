import ImpDichotomy.CSP.CongruenceMergeTemplate
import ImpDichotomy.CSP.BinaryBoundaryProjection

/-!
# Actual first-coordinate stability of copied Upsilon formulas

Every copied constraint mentioning the first boundary name has the
literal first congruence symbol.  Updating that name within its class
preserves both arguments of that actual congruence table, including a
repeated scope.  All other constraints retain their actual tuple.
-/

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra Relations OrbitCover

variable {D : Type} [Fintype D] {k : ℕ} {w : (Fin k → D) → D}

theorem scope_zero_forces_symbol_zero (c d e : OperationCongruence w)
    (r : Constraint (language c d e) (Fin 3)) (hr : r ∈ (problem c d e).constraints)
    (i : Fin ((language c d e).arity r.symbol)) (hi : r.scope i = 0) : r.symbol = (0 : Fin 3) := by
  simp only [problem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rfl
  · change Fin 2 at i
    fin_cases i <;> simp [atom, scope] at hi
  · change Fin 2 at i
    fin_cases i <;> simp [atom, scope] at hi

theorem copied_first_forces_symbol_zero (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary)
    (r : Constraint (language c d e) C.carrier) (hr : r ∈ C.problem.constraints)
    (i : Fin ((language c d e).arity r.symbol)) (hi : r.scope i = C.free 0) : r.symbol = (0 : Fin 3) := by
  apply scope_zero_forces_symbol_zero c d e (r.renameVariables C.parent) (C.constraint_parent r hr) i
  change C.parent (r.scope i) = 0
  rw [hi, C.parent_free]
  rfl

theorem copied_first_stable (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] :
    StableAt C.problem.Solutions (C.free 0) (congruencePairs c) := by
  intro s hs b hsb r hr
  by_cases hsymbol : r.symbol = (0 : Fin 3)
  · have hold : c.setoid.r (s (r.scope (0 : Fin 2))) (s (r.scope (1 : Fin 2))) := by
      have h := (mem_table c d e r.symbol (s ∘ r.scope)).mp (hs r hr)
      simpa only [hsymbol, symbolCongruence, Matrix.cons_val_zero, Function.comp_apply] using h
    have harg (i : Fin 2) : c.setoid.r (s (r.scope i))
        (Function.update s (C.free 0) b (r.scope i)) := by
      by_cases hi : r.scope i = C.free 0
      · rw [hi, Function.update_self]
        exact hsb
      · rw [Function.update_of_ne hi]
    have hnew := c.setoid.trans (c.setoid.symm (harg 0)) (c.setoid.trans hold (harg 1))
    apply (mem_table c d e r.symbol _).mpr
    simpa only [hsymbol, symbolCongruence, Matrix.cons_val_zero, Function.comp_apply] using hnew
  · have hne (i : Fin ((language c d e).arity r.symbol)) : r.scope i ≠ C.free 0 :=
      fun hi => hsymbol (copied_first_forces_symbol_zero c d e C r hr i hi)
    change (Function.update s (C.free 0) b ∘ r.scope) ∈ (language c d e).table r.symbol
    have heq : Function.update s (C.free 0) b ∘ r.scope = s ∘ r.scope := by
      funext i
      exact Function.update_of_ne (hne i) _ _
    rw [heq]
    exact hs r hr

theorem copied_free_injective (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) : Function.Injective C.free := by
  intro i j hij
  apply boundary_injective
  exact (C.parent_free i).symm.trans ((congrArg C.parent hij).trans (C.parent_free j))

theorem copied_boundary_first_stable (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] :
    StableAt (BinaryBoundary.relation C.problem.Solutions C.free) 0 (congruencePairs c) :=
  BinaryBoundary.relation_stableAt C.free (copied_free_injective c d e C) (copied_first_stable c d e C)

end ImpDichotomy.CSP.CongruenceMerge

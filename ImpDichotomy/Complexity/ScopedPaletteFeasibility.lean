import ImpDichotomy.Complexity.ScopedPaletteSemantics
import ImpDichotomy.Complexity.ScopedDomainRestoreCorrectness

/-! # Feasibility and domain checks retain zero-arity and inactive-slot semantics -/

namespace ImpDichotomy.Complexity.ScopedPaletteMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

theorem domain_at_position (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c∈P.constraints) (hcard : c.scope.card≤R)
    (j : Fin ((RelationPaletteMachine.language D R).arity (numberedConstraint P c hc hcard).symbol)) :
    numberedDomains P ((numberedConstraint P c hc hcard).scope j)=P.domains (positionEquiv c hcard j).val := by
  change P.domains ((finiteScopeIndex P.vars).symm (finiteScopeIndex P.vars ⟨(positionEquiv c hcard j).val,_⟩)).val=_
  rw [Equiv.symm_apply_apply]

theorem numbered_feasible_implies (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (h : CSP.constraintsFeasibleCheck (numberedInstance P hcard) (numberedDomains P)=true) : P.ConstraintsFeasible := by
  intro c hc
  have hq := List.all_eq_true.mp h (numberedConstraint P c hc (hcard c hc))
    (List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,rfl⟩)
  obtain ⟨u,hu,hadm⟩:=(decide_eq_true_eq.mp hq)
  refine ⟨fun x => u ((positionEquiv c (hcard c hc)).symm x),?_⟩
  apply (c.mem_admissibleTable P.domains _).mpr
  refine ⟨(mem_symbol_table c (hcard c hc) u).mp hu,?_⟩
  intro x
  have hx := hadm.1 ((positionEquiv c (hcard c hc)).symm x)
  rw [domain_at_position] at hx
  simpa only [Equiv.apply_symm_apply] using hx

theorem numberedDomains_restored (P : CSP.ScopedInstance (Fin n) D) (B : CSP.Domains (Fin P.vars.card) D) :
    numberedDomains (P.withDomains (ScopedDomainRestoreMachine.restoredDomains P B))=B := by
  funext i
  change ScopedDomainRestoreMachine.restoredDomains P B ((finiteScopeIndex P.vars).symm i).val=_
  rw [ScopedDomainRestoreMachine.restoredDomains,dif_pos ((finiteScopeIndex P.vars).symm i).property]
  change B (finiteScopeIndex P.vars ((finiteScopeIndex P.vars).symm i))=_
  rw [Equiv.apply_symm_apply]

end ImpDichotomy.Complexity.ScopedPaletteMachine

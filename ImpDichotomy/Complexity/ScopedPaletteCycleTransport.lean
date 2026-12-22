import ImpDichotomy.Complexity.MachineScopedPreprocessing
import ImpDichotomy.CSP.ConstraintCycleTransport

/-! # Prescribed-path cycle certificates return to the exact scoped source -/

namespace ImpDichotomy.Complexity.ScopedPaletteMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

theorem coded_constraint_lifts (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) :
    ∀c∈P.codedInstance.constraints,∃q∈(numberedInstance P hcard).constraints,
      Nonempty (CSP.ConstraintCoordinateTransport (finiteScopeIndex P.vars) c q) := by
  intro source hsource
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hsource
  let c := P.constraints.get i
  have hc : c∈P.constraints := List.get_mem _ i
  let q := numberedConstraint P c hc (hcard c hc)
  let pos : Fin c.scope.card ≃ Fin ((RelationPaletteMachine.language D R).arity q.symbol) :=
    (finiteScopeIndex c.scope).symm.trans (positionEquiv c (hcard c hc)).symm
  refine ⟨q,List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,rfl⟩,⟨?_⟩⟩
  refine ⟨pos,?_,?_⟩
  · intro j
    change finiteScopeIndex P.vars ⟨(positionEquiv c (hcard c hc) (pos j)).val,_⟩=
      finiteScopeIndex P.vars ((P.codedConstraint i).scope j)
    apply congrArg (finiteScopeIndex P.vars)
    apply Subtype.ext
    change (positionEquiv c (hcard c hc) (pos j)).val=((finiteScopeIndex c.scope).symm j).val
    exact congrArg (fun x : c.scope => x.val)
      ((positionEquiv c (hcard c hc)).apply_symm_apply ((finiteScopeIndex c.scope).symm j))
  · intro a
    change (fun j => a (pos.symm j))∈(RelationPaletteMachine.language D R).table (symbol c (hcard c hc)) ↔
      a∈P.codedLanguage.table i
    rw [mem_symbol_table,P.mem_codedLanguage_table]
    change (fun x : c.scope => a (finiteScopeIndex c.scope (positionEquiv c (hcard c hc)
      ((positionEquiv c (hcard c hc)).symm x))))∈c.table ↔ _
    simp only [Equiv.apply_symm_apply]
    rfl

theorem numbered_oneConsistent_implies (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (h : CSP.IsOneConsistent (numberedInstance P hcard) (numberedDomains P)) : P.IsOneConsistent := by
  apply P.coded_oneConsistent_iff.mp
  exact CSP.oneConsistent_of_coordinate_lifts (finiteScopeIndex P.vars) (coded_constraint_lifts P hcard)
    P.codedDomains (numberedDomains P) (by intro x; simp [numberedDomains,CSP.ScopedInstance.codedDomains]) h

theorem numbered_cycleConsistent_implies (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (h : CSP.IsCycleConsistent (numberedInstance P hcard) (numberedDomains P)) : P.IsCycleConsistent :=
  CSP.cycleConsistent_of_coordinate_lifts (finiteScopeIndex P.vars) (coded_constraint_lifts P hcard)
    P.codedDomains (numberedDomains P) (by intro x; simp [numberedDomains,CSP.ScopedInstance.codedDomains]) h

end ImpDichotomy.Complexity.ScopedPaletteMachine

namespace ImpDichotomy.Complexity.ScopedPreprocessingMachine

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

theorem cycle_ok_scoped (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : cycle (R := R) raw=(false,(false,(0,∅)))) : P.IsCycleConsistent := by
  rw [cycle_on_representation P hcard raw hraw] at h
  have hc := CSP.checkFiniteCycleConsistency_correct (ScopedPaletteMachine.numberedInstance P hcard)
    (ScopedPaletteMachine.numberedDomains P)
  cases he : CSP.checkFiniteCycleConsistency (ScopedPaletteMachine.numberedInstance P hcard)
      (ScopedPaletteMachine.numberedDomains P) with
  | noSolution => simp only [he,CycleConsistencyMachine.codeResult,Prod.mk.injEq,Bool.true_eq_false,false_and] at h
  | reduce i values => simp only [he,CycleConsistencyMachine.codeResult,Prod.mk.injEq,Bool.true_eq_false,false_and,and_false] at h
  | ok =>
    rw [he] at hc
    exact ScopedPaletteMachine.numbered_cycleConsistent_implies P hcard hc

end ImpDichotomy.Complexity.ScopedPreprocessingMachine

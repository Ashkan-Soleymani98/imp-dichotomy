import ImpDichotomy.Complexity.ScopedCycleResultCorrectness
import ImpDichotomy.CSP.PairLocalClosure

/-! # Actual scoped cycle reductions retain the compatible source operation -/

namespace ImpDichotomy.Complexity.ScopedCycleResultMachine

open Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {R n m : ℕ}

theorem check_spec_closed (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (w : (Fin m → D) → D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) :
    ∃output : CSP.CycleCheckResult P.vars D,
      check (R := R) raw=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.CycleCheckCorrect P.codedInstance P.codedDomains output ∧
      ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D) := by
  have ht : ∀c∈(ScopedPaletteMachine.numberedInstance P hcard).constraints,
      ∀a : Fin m → Fin ((RelationPaletteMachine.language D R).arity c.symbol) → D,
        (∀i,a i∈(RelationPaletteMachine.language D R).table c.symbol) →
          (fun x => w (fun i => a i x))∈(RelationPaletteMachine.language D R).table c.symbol := by
    intro c hc
    obtain ⟨source,_,rfl⟩:=List.mem_map.mp hc
    exact ScopedPaletteMachine.numberedConstraint_preserves w P source.val source.property (hcard _ source.property)
      (htables _ source.property)
  let output := CSP.checkFiniteCycleConsistency (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)
  refine ⟨sourceResult P output,?_,sourceResult_correct P hcard output (CSP.checkFiniteCycleConsistency_correct _ _),?_⟩
  · rw [check_on_representation P hcard raw hraw,code_sourceResult]
  · intro x values hout
    cases he : output with
    | noSolution => simp only [he,sourceResult] at hout; cases hout
    | ok => simp only [he,sourceResult] at hout; cases hout
    | reduce i vals =>
      simp only [he,sourceResult] at hout
      cases hout
      exact CSP.checkCycleConsistency_reduction_isSubuniverse_of_listed
        (ScopedPaletteMachine.numberedInstance P hcard) w (ScopedPaletteMachine.numberedDomains P) (List.finRange _)
        (fun i => hclosed ((finiteScopeIndex P.vars).symm i).val) ht i values he

end ImpDichotomy.Complexity.ScopedCycleResultMachine

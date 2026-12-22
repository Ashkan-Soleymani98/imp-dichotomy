import ImpDichotomy.Complexity.MachineScopedCycleResult

/-! # Exact original scoped checker contract after actual index relabeling -/

namespace ImpDichotomy.Complexity.ScopedCycleResultMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

def sourceResult (P : CSP.ScopedInstance (Fin n) D) : CSP.CycleCheckResult (Fin P.vars.card) D → CSP.CycleCheckResult P.vars D
  | .noSolution => .noSolution
  | .reduce i values => .reduce ((finiteScopeIndex P.vars).symm i) values
  | .ok => .ok

theorem sourceResult_correct (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (output : CSP.CycleCheckResult (Fin P.vars.card) D)
    (h : CSP.CycleCheckCorrect (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P) output) :
    CSP.CycleCheckCorrect P.codedInstance P.codedDomains (sourceResult P output) := by
  cases output with
  | noSolution =>
    intro hP
    obtain ⟨φ,hφ,hdom⟩:=hP
    have hs := (P.codedInstance_solution_iff φ).mp ⟨hφ,hdom⟩
    exact h ((ScopedPaletteMachine.numberedInstance_satisfiable_iff P hcard).mpr ⟨φ,hs⟩)
  | reduce i values =>
    obtain ⟨hne,hproper,hvalues⟩:=h
    refine ⟨hne,hproper,?_⟩
    intro φ hφ hdom
    let ψ : Fin P.vars.card → D := fun j => φ ((finiteScopeIndex P.vars).symm j)
    have hψ : ψ∈(ScopedPaletteMachine.numberedInstance P hcard).Solutions ∧
        CSP.Respects (ScopedPaletteMachine.numberedDomains P) ψ := by
      apply (ScopedPaletteMachine.numberedInstance_solution_iff P hcard ψ).mpr
      have hs := (P.codedInstance_solution_iff φ).mp ⟨hφ,hdom⟩
      simpa only [ψ,Equiv.symm_apply_apply] using hs
    exact hvalues ψ hψ.1 hψ.2
  | ok => exact ScopedPaletteMachine.numbered_cycleConsistent_implies P hcard h

theorem code_sourceResult (P : CSP.ScopedInstance (Fin n) D) (output : CSP.CycleCheckResult (Fin P.vars.card) D) :
    CycleConsistencyMachine.codeResult (fun i => ((finiteScopeIndex P.vars).symm i).val.val) output=
      CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) (sourceResult P output) := by
  cases output <;> rfl

theorem check_spec (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ∃output : CSP.CycleCheckResult P.vars D,
      check (R := R) raw=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.CycleCheckCorrect P.codedInstance P.codedDomains output := by
  let output := CSP.checkFiniteCycleConsistency (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)
  refine ⟨sourceResult P output,?_,sourceResult_correct P hcard output (CSP.checkFiniteCycleConsistency_correct _ _)⟩
  rw [check_on_representation P hcard raw hraw,code_sourceResult]

end ImpDichotomy.Complexity.ScopedCycleResultMachine

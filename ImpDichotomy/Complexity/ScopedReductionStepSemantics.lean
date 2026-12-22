import ImpDichotomy.Complexity.MachineScopedReductionStep
import ImpDichotomy.Complexity.ScopedCycleLocalClosure
import ImpDichotomy.CSP.TreeDuality
import ImpDichotomy.Complexity.IrreducibilityBoundedCorrectness

/-! # Source invariants for the combined actual preprocessing step

The semantic smaller-input hypothesis concerns represented compatible
instances only. The machine certificate remains total on all raw arrays.
-/

namespace ImpDichotomy.Complexity.ScopedReductionStepMachine

open Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

def StateSpec (P : CSP.ScopedInstance (Fin n) D) (w : (Fin m → D) → D) (output : Result (D := D)) : Prop :=
  ∃B : CSP.Domains (Fin n) D,
    ScopedInstanceMachine.Represents (P.withDomains B) output.2.2 ∧
    (∀x,B x⊆P.domains x) ∧ (P.withDomains B).Solutions=P.Solutions ∧
    (∀x,IsSubuniverse w (B x : Set D)) ∧
    (output.1=true → ¬P.Solutions.Nonempty) ∧
    (output.1=false → output.2.1=true → CSP.domainMass B<CSP.domainMass P.domains) ∧
    (output.1=false → output.2.1=false →
      (P.withDomains B).IsOneConsistent ∧ (P.withDomains B).IsCycleConsistent ∧ (P.withDomains B).IsIrreducible ∧
        (P.withDomains B).NonemptyDomains ∧ (P.withDomains B).ConstraintsFeasible)

theorem finish_code (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (output : CSP.CycleCheckResult P.vars D) :
    finish (raw,CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output)=
      match output with
      | .noSolution => (true,(false,raw))
      | .reduce x values => (false,(true,ScopedDomainUpdateMachine.update (raw,(x.val.val,values))))
      | .ok => (false,(false,raw)) := by
  cases output <;> rfl

theorem finish_spec (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (w : (Fin m → D) → D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (output : CSP.CycleCheckResult P.vars D)
    (hcheck : CSP.IrreducibilityCheckCorrect P output)
    (hvalues : ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D))
    (hterminal : output=.ok → P.IsOneConsistent ∧ P.IsCycleConsistent ∧ P.NonemptyDomains ∧ P.ConstraintsFeasible) :
    StateSpec P w (finish (raw,CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output)) := by
  rw [finish_code]
  cases output with
  | noSolution =>
    refine ⟨P.domains,hraw,fun _ => Finset.Subset.refl _,rfl,hclosed,?_,?_,?_⟩
    · intro _
      exact hcheck
    · intro h
      cases h
    · intro h
      cases h
  | reduce x values =>
    obtain ⟨_,hproper,hkeep⟩:=hcheck
    refine ⟨ScopedDomainUpdateMachine.updatedDomains P x.val values,
      ScopedDomainUpdateMachine.update_represents P raw hraw x.val values,
      ScopedDomainUpdateMachine.updatedDomains_subset P x.val values hproper.subset,
      ScopedDomainUpdateMachine.update_solutions_eq P x values hproper.subset hkeep,
      ScopedDomainUpdateMachine.updatedDomains_isSubuniverse P x.val values w hclosed (hvalues _ _ rfl),?_,?_,?_⟩
    · intro h
      cases h
    · intro _ _
      exact ScopedDomainUpdateMachine.updatedDomains_mass_lt P x.val values hproper
    · intro _ h
      cases h
  | ok =>
    refine ⟨P.domains,hraw,fun _ => Finset.Subset.refl _,rfl,hclosed,?_,?_,?_⟩
    · intro h
      cases h
    · intro _ h
      cases h
    · intro _ _
      exact ⟨(hterminal rfl).1,(hterminal rfl).2.1,hcheck,(hterminal rfl).2.2.1,(hterminal rfl).2.2.2⟩

theorem cycle_nonok_irreducibility_contract (P : CSP.ScopedInstance (Fin n) D)
    (output : CSP.CycleCheckResult P.vars D)
    (h : CSP.CycleCheckCorrect P.codedInstance P.codedDomains output) (hnot : output≠.ok) :
    CSP.IrreducibilityCheckCorrect P output := by
  cases output with
  | noSolution =>
    intro hP
    obtain ⟨φ,hφ⟩:=hP
    exact h ⟨φ,(P.codedInstance_solution_iff φ).mpr hφ⟩
  | reduce x values =>
    obtain ⟨hne,hproper,hkeep⟩:=h
    refine ⟨hne,hproper,?_⟩
    intro φ hφ
    have hc := (P.codedInstance_solution_iff φ).mpr hφ
    exact hkeep φ hc.1 hc.2
  | ok => exact False.elim (hnot rfl)

theorem afterCycle_spec (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) (hone : P.IsOneConsistent)
    (hnonempty : P.NonemptyDomains) (hfeasible : P.ConstraintsFeasible)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    StateSpec P w (afterCycle (R := R) domain w solve raw) := by
  obtain ⟨cycle,hcycle,hcycleCorrect,hcycleClosed⟩:=ScopedCycleResultMachine.check_spec_closed P hcard raw hraw w hclosed htables
  cases cycle with
  | noSolution =>
    have hf := finish_spec P raw hraw w hclosed .noSolution
      (cycle_nonok_irreducibility_contract P .noSolution hcycleCorrect (by intro h; cases h)) hcycleClosed
      (by intro h; cases h)
    simpa only [afterCycle,hcycle,CycleConsistencyMachine.codeResult,Bool.true_or,if_true] using hf
  | reduce x values =>
    have hf := finish_spec P raw hraw w hclosed (.reduce x values)
      (cycle_nonok_irreducibility_contract P (.reduce x values) hcycleCorrect (by intro h; cases h)) hcycleClosed
      (by intro h; cases h)
    simpa only [afterCycle,hcycle,CycleConsistencyMachine.codeResult,Bool.false_or,if_true] using hf
  | ok =>
    have hpcycle : P.IsCycleConsistent := hcycleCorrect
    obtain ⟨output,houtput,hcorrect,hvalues⟩:=IrreducibilityCheckerMachine.check_correct_of_smaller_bounded_representation
      domain w hw P hcard hone raw hraw hclosed htables hpcycle solve hIH
    have hf := finish_spec P raw hraw w hclosed output hcorrect hvalues (fun _ => ⟨hone,hpcycle,hnonempty,hfeasible⟩)
    simpa only [afterCycle,hcycle,CycleConsistencyMachine.codeResult,Bool.false_or,Bool.false_eq_true,if_false,houtput] using hf

end ImpDichotomy.Complexity.ScopedReductionStepMachine

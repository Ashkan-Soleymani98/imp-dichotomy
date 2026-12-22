import ImpDichotomy.Complexity.NonlinearWeakerState
import ImpDichotomy.Complexity.MaintainedCrucialTerminalCertificate
import ImpDichotomy.Complexity.MaintainedRepresentativeQueryGuards
import ImpDichotomy.Complexity.MachineMaintainedLearningBranch
import ImpDichotomy.Complexity.MachineActiveLinearCoordinateNames
import ImpDichotomy.CSP.ScopedCrucialConnectivity
import ImpDichotomy.CSP.ScopedNativeCycleReadback

/-!
# Exact guards of the actual nonlinked first-representative query

The instance is extracted from the real maximal run. Its domains and names
are the original reference domains and names, not merely isomorphic data.
Its proper component calls therefore use the parent's actual strict-domain
induction hypothesis. Individual original solutions still satisfy every
selected weakened constraint. No quotient solution is lifted here.
-/

namespace ImpDichotomy.Complexity.MaintainedNonlinkedQuery

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Heterogeneous LinearEquationDictionary
open MaintainedLinearChartMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

/-- All binary coordinate names and flattened matrix columns retain the
literal reference order, including zero-dimensional prime blocks. -/
theorem query_coordinates (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : MaintainedEquationChartMachine.Input (D := D)) (p : ℕ) :
    ActiveLinearCoordinateMachine.columns w hm p (MaintainedLinearRoundMachine.query w hm R solve input)=
      ActiveLinearCoordinateMachine.columns w hm p input.2 ∧
    ActiveLinearCoordinateNameMachine.names w hm p (MaintainedLinearRoundMachine.query w hm R solve input)=
      ActiveLinearCoordinateNameMachine.names w hm p input.2 := by
  simp only [ActiveLinearCoordinateMachine.columns,ActiveLinearCoordinateNameMachine.names,
    MaintainedLinearRoundMachine.query_names,MaintainedLinearRoundMachine.query_domains]
  exact ⟨trivial,trivial⟩

/-- This is the same literal available representative selected by the actual
run. Every premise is a guard of the source terminal or of the actual branch. -/
theorem actual_nonlinked_query
    (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (hbad : MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false)
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=true) :
    ∃flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length→Bool,
      let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
      ScopedInstanceMachine.Represents Q (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)) ∧
      Q.vars=P.vars ∧ Q.domains=P.domains ∧ Q.maxDomainSize=P.maxDomainSize ∧
      Q.BoundedArity R ∧
      (∀x,IsSubuniverse w (Q.domains x : Set D)) ∧
      (∀c∈Q.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D))) ∧
      Q.NonemptyDomains ∧ Q.IsCycleConsistent ∧ ¬Q.IsFragmented ∧ ¬Q.IsLinked ∧
      LinearFibreCallMachine.SmallerCorrect Q w R solve ∧
      (∀ψ : P.vars→D,ψ∈P.Solutions → ψ∈Q.Solutions) ∧
      (∀x : P.vars,LinearEquationDictionary.variableWitness w hm Q hclosed hterm.1.2.2.2.1 x=
        LinearEquationDictionary.variableWitness w hm P hclosed hterm.1.2.2.2.1 x) := by
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  obtain ⟨flags,t,hflags,hrep,hflag,ht,hname,hcr,hcompat,hcover,hcycle,hirr,hweak,hcoverage⟩ :=
    actual_crucial_terminal_certificate w hm hw P hclosed hterm.1.2.2.2.1 hbound htables
      hterm.1.2.1 hterm.1.2.2.1 hterm.2 hmax hterm.1.2.2.2.2.2.2 raw hraw charts solve hIH hbad
  let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
  have hrep' : ScopedInstanceMachine.Represents Q
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)) := hrep
  have hself : Q.withDomains P.domains=Q := rfl
  have hcycle' : Q.IsCycleConsistent := by
    have h := Q.cycleConsistent_of_domainSystem_pathCycle ⟨P.domains,hclosed⟩ hcycle
    rwa [hself] at h
  have hnl : ¬Q.IsLinked := by
    intro hlinked
    have hfalse := (MaintainedLearningBranchMachine.selection_false_iff_linked w hm R solve (rows,raw)
      Q (Q.coded_oneConsistent_iff.mp hcycle'.1) hrep').mpr hlinked
    rw [hbranch] at hfalse
    cases hfalse
  refine ⟨flags,hrep',rfl,rfl,rfl,representative_boundedArity w P hbound raw hraw flags,
    hclosed,representative_tables_closed w P hbound raw hraw flags,hterm.1.2.2.2.1,hcycle',
    Q.not_fragmented_of_domainSystem_crucial ⟨P.domains,hclosed⟩ hcr,hnl,?_,?_,?_⟩
  · exact hIH
  · intro ψ hψ
    let a : ∀x : P.vars,(P.domains x.val : Set D) := fun x=>⟨ψ x,hψ.1 x⟩
    have ha : a∈(P.domainSystem ⟨P.domains,hclosed⟩).Solutions :=
      (P.domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a).mpr hψ
    have hb := (Q.domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a).mp (hcover.solution_pullback ha)
    exact hb
  · intro x
    rfl

end ImpDichotomy.Complexity.MaintainedNonlinkedQuery

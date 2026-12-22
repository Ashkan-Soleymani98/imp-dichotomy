import ImpDichotomy.Complexity.MaintainedCrucialRunCoverage
import ImpDichotomy.Complexity.AvailableRepresentativeIrreducibility

/-!
# Complete literal crucial certificate at the recomputed maintained-chart probe

All native covering/algebra/consistency guards follow from source terminal
properties. Every replacement covers the entire maintained mixed-prime
affine target using actual smaller CSP program calls. The reported named
probe is preserved exactly, and no trial coverage, cruciality, native
irreducibility or quotient lifting hypothesis is supplied by the caller.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CSP.Heterogeneous CrucialMaskMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem actual_crucial_terminal_certificate
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsub : IsSubdirectRelation ((P.domainSystem ⟨P.domains,hclosed⟩).solutionsAfterAllWeakenings
      (P.domainOperations ⟨P.domains,hclosed⟩)))
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hbad : CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=false) :
    let state := crucialState w hm R charts solve raw
    let report := MaximalCrucialQueryMachine.report solve state
    ∃ (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
      (t : LinearAffineProbeMachine.Probe),
      let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
      let A : ClosedDomains (X := Fin n) w := ⟨P.domains,hclosed⟩
      state.2.2=pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) ∧
      ScopedInstanceMachine.Represents Q (CrucialRepresentativeMachine.query state) ∧
      report.2.1=true ∧ t∈probes w hm charts ∧ report.2.2=assignment w hm (t,(charts,raw)) ∧
      (Q.domainSystem A).IsCrucial (P.domainOperations A)
        (nativeDomains w hm P hclosed hne raw hraw (probeVector w hm P hclosed hne raw hraw charts t)) ∧
      (∀ j,((Q.domainSystem A).constraint j).Compatible (P.domainOperations A)) ∧
      ExpandedCovering (P.domainSystem A) id (Q.domainSystem A) ∧
      (Q.domainSystem A).IsPathCycleConsistent ∧ Q.IsIrreducible ∧
      IsSubdirectRelation ((Q.domainSystem A).solutionsAfterAllWeakenings (P.domainOperations A)) ∧
      ∀ (selected : Fin Q.constraints.length) z,z∈affineTarget w hm raw charts →
        ∃ a∈nativeFibre w hm P hclosed hne raw hraw z,
          a∈(Q.domainSystem A).solutionsAfterWeakening (P.domainOperations A) selected := by
  obtain ⟨flags,t,hflags,hrep,hflag,ht,hname,hcr⟩ :=
    actual_crucial_report w hm hw P hclosed hne hbound htables hmax hproper raw hraw charts solve hIH hbad
  refine ⟨flags,t,hflags,hrep,hflag,ht,hname,hcr,?_,?_,?_,?_,?_,?_⟩
  · exact LocalWeakeningMachine.availableRepresentatives_compatible P hbound hclosed raw hraw flags
  · exact LocalWeakeningMachine.availableRepresentatives_expanded P hbound hclosed raw hraw flags
  · exact LocalWeakeningMachine.availableRepresentatives_pathCycle P hbound hclosed raw hraw flags hne hcycle
  · exact LocalWeakeningMachine.availableRepresentatives_irreducible P hbound hclosed hne raw hraw flags hirr
  · exact LocalWeakeningMachine.availableRepresentatives_allWeaker_subdirect P hbound hclosed raw hraw flags hsub
  · intro selected z hz
    exact actual_flags_afterWeakening_coverage w hm hw P hclosed hne hbound hmax hproper raw hraw charts solve hIH flags hflags selected z hz

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

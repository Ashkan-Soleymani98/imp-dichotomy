import ImpDichotomy.CSP.CrucialCoverStates
import ImpDichotomy.CSP.RenamedForkData
import ImpDichotomy.CSP.MutualCrucialInductionHypotheses
import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.NumberedCoverIrreducibility

/-!
# Actual fork data at every normalized crucial state from the smaller IH

Onto parent maps preserve the actual proper minimal reduction. Copied
final profiles are bounded by the original smaller final profile.
One-consistency, cycle consistency and irreducibility come from the
proved expanded-cover transports, using explicit feasible-nullary data
instead of an ambient solution assumption. The exact smaller-final 9.8
one-step induction hypothesis then gives fork data at the actual numbered
system, and the checked row inverse gives it on the literal local variable
type used by T2/T3.
-/

namespace ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

open Algebra AlgebraicReductions ScopedInstance

variable {n r bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}
  (S : CrucialCoverState (P.domainSystem A) (P.domainOperations A) (fun x => A.relative T x.val))

theorem numbered_forkData_of_smaller_IH
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hfinal : DomainProfile.domainRank P.vars T.domains<bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hnull : P.NullaryFeasible)
    (hIH : SmallerOneStepCriticalityIH w bound) :
    ForkData S.cover.numberedSystem (fun y => P.domainOperations A (S.cover.numberedParent y)) := by
  let C := S.cover
  have hneP : P.NonemptyDomains := by
    intro x hx
    obtain ⟨a,ha⟩ := hne x hx
    refine ⟨a,?_⟩
    rw [←hA]
    exact hmin.1.1 x ha
  let initial := P.initialStrategy A hA hcycle.oneConsistent hneP hnull
  have hcycleC := initial.expandedCover_pathCycle hcycle C.numberedParent C.numberedSystem C.numbered_cover
  have hirrC := initial.numberedCoverStrategy_irreducible hcycle hirr C
  have hproperC : IsProperReduction C.numberedSystem.toScoped (C.numberedCopiedDomains A)
      (C.numberedCopiedDomains T) := by
    apply hproper.copy_of_parent_surjective (fun y => (C.numberedParent y).val)
    intro x hx
    obtain ⟨y,hy⟩ := C.numberedParent_surjective S.parent_surjective ⟨x,hx⟩
    exact ⟨y,Finset.mem_univ _,congrArg Subtype.val hy⟩
  have hfinalC : DomainProfile.domainRank C.numberedSystem.toScoped.vars
      (C.numberedCopiedDomains T).domains<bound := by
    apply lt_of_le_of_lt _ hfinal
    exact DomainProfile.domainRank_reindex_le P.vars Finset.univ
      (fun y => (C.numberedParent y).val) T.domains (fun y _ => (C.numberedParent y).property)
  exact hIH (C.numberedCopiedDomains A) (C.numberedCopiedDomains T) C.numberedSystem
    (C.system.renameVariables_scope_injective C.variableNumbering C.normalized.scope_injective)
    C.numbered_preserved kind (C.numbered_copied_minimal hmin) hproperC hfinalC
    (C.numbered_copied_nonempty hne) (C.numbered_copied_oneConsistent hmin.1.1 hne hone)
    hcycleC hirrC S.numbered_crucial

theorem forkData_of_smaller_IH
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hfinal : DomainProfile.domainRank P.vars T.domains<bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hnull : P.NullaryFeasible)
    (hIH : SmallerOneStepCriticalityIH w bound) :
    ForkData S.cover.system (fun y => P.domainOperations A (S.cover.parent y)) :=
  ForkData.of_renameVariables S.cover.variableNumbering
    (S.numbered_forkData_of_smaller_IH hmin hproper hA hfinal hne hone hcycle hirr hnull hIH)

end ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

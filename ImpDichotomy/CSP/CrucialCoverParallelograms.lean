import ImpDichotomy.CSP.RankedCrucialCoverForks
import ImpDichotomy.CSP.NativeOneStepParallelogramCorollary
import ImpDichotomy.CSP.RenamedParallelograms

/-!
# Full parallelogram data at actual source-9.6/9.13 crucial cover states

Proper minimal reduction gives the strictly smaller final rank. The actual
cover retains the copied minimal step, cycle consistency, irreducibility
and cruciality. Smaller-final 9.8 therefore supplies full PPP at every
actual current constraint, including after the finite numbering is undone.
No ambient solution or additional parallelogram induction hypothesis is used.
-/

namespace ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

open Algebra AlgebraicReductions ScopedInstance Relations

variable {n r bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}
  (S : CrucialCoverState (P.domainSystem A) (P.domainOperations A) (fun x => A.relative T x.val))

theorem numbered_parallelogram_of_smaller_IH
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hfinal : DomainProfile.domainRank P.vars T.domains<bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hnull : P.NullaryFeasible)
    (hIH : SmallerStrategyCriticalityIH w bound) :
    ∀ j,HasParallelogramProperty (S.cover.numberedSystem.constraint j).relation := by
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
  exact hIH.native_oneStep_parallelogram (C.numberedCopiedDomains A) (C.numberedCopiedDomains T)
    C.numberedSystem (C.system.renameVariables_scope_injective C.variableNumbering C.normalized.scope_injective)
    C.numbered_preserved (C.numbered_copied_minimal hmin) hproperC hfinalC
    (C.numbered_copied_nonempty hne) (C.numbered_copied_oneConsistent hmin.1.1 hne hone)
    hcycleC hirrC S.numbered_crucial

theorem parallelogram_of_smaller_IH
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hfinal : DomainProfile.domainRank P.vars T.domains<bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hnull : P.NullaryFeasible)
    (hIH : SmallerStrategyCriticalityIH w bound) :
    ∀ j,HasParallelogramProperty (S.cover.system.constraint j).relation := by
  intro j
  exact (S.cover.system.constraint j).parallelogram_of_renamed
    S.cover.variableNumbering.symm S.cover.variableNumbering S.cover.variableNumbering.symm_apply_apply
    (S.numbered_parallelogram_of_smaller_IH hmin hproper hA hfinal hne hone hcycle hirr hnull hIH j)

theorem parallelogram_of_ranked_not_connected
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hbound : DomainProfile.domainRank P.vars A.domains≤bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (F : ForkData (P.domainSystem A) (P.domainOperations A))
    (hcr : (P.domainSystem A).IsCrucial (P.domainOperations A) (fun x => A.relative T x.val))
    (hnot : ¬F.IsConnected) (hIH : SmallerStrategyCriticalityIH w bound) :
    ∀ j,HasParallelogramProperty (S.cover.system.constraint j).relation :=
  S.parallelogram_of_smaller_IH hmin hproper hA ((hmin.domainRank_lt hproper hw hr).trans_le hbound)
    hne hone hcycle hirr (nullaryFeasible_of_crucial_forks_not_connected F hcr hnot) hIH

end ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

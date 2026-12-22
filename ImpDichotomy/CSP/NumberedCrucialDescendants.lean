import ImpDichotomy.CSP.NumberedCrucialReductions
import ImpDichotomy.CSP.CrucialLinkedDescendants

/-! # Concrete numbered-countermodel application of the mutual source 9 step -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}

theorem NormalizedExpandedCover.numbered_copied_proper
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (honto : Function.Surjective C.parent) (hproper : IsProperReduction P A T) :
    IsProperReduction C.numberedSystem.toScoped (C.numberedCopiedDomains A) (C.numberedCopiedDomains T) := by
  apply hproper.copy_of_parent_surjective (fun y => (C.numberedParent y).val)
  intro x hx
  obtain ⟨y,hy⟩ := C.numberedParent_surjective honto ⟨x,hx⟩
  exact ⟨y,Finset.mem_univ _,congrArg Subtype.val hy⟩

theorem NormalizedExpandedCover.exists_linked_descendant_of_copied_minimal
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (honto : Function.Surjective C.parent)
    {kind : ReductionKind} (hkind : kind≠.linear)
    (hmin : IsMinimalReductionOfType P kind A T) (hproper : IsProperReduction P A T)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hne : (P.withDomains T.domains).NonemptyDomains) (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcr : C.system.IsCrucial (fun y => P.domainOperations A (C.parent y))
      (fun y => A.relative T (C.parent y).val))
    (bound : ℕ) (hbound : DomainProfile.domainRank P.vars A.domains ≤ bound)
    (h97 : SmallerNonlinearIH w bound) (h98 : SmallerOneStepCriticalityIH w bound)
    (h96 : EarlierConnectedCoverIH w bound) :
    Nonempty (CrucialLinkedDescendant C.numberedSystem
      (fun y => (C.numberedCopiedDomains A).operation y)
      (fun y => (C.numberedCopiedDomains A).relative (C.numberedCopiedDomains T) y)) := by
  have hcopyMin := C.numbered_copied_minimal hmin
  have hcopyProper := C.numbered_copied_proper honto hproper
  obtain ⟨hpath,hphysicalIrr⟩ := C.numbered_cycle_irreducible hA hcycle hirr hsat
  have hinj : ∀ j,Function.Injective (C.numberedSystem.constraint j).scope :=
    C.system.renameVariables_scope_injective C.variableNumbering C.normalized.scope_injective
  exact (C.numbered_copied_crucial hcr).exists_linked_connected_descendant_of_mutual_IH
    (C.numberedCopiedDomains A) (C.numberedCopiedDomains T) C.numberedSystem hkind hcopyMin hcopyProper
    (C.numbered_copied_nonempty hne) (C.numbered_copied_oneConsistent hmin.1.1 hne hone)
    hinj C.numbered_preserved hw hr hpath hphysicalIrr bound
    (C.numbered_ambient_rank_le.trans hbound) h97 h98 h96

end ImpDichotomy.CSP.Heterogeneous

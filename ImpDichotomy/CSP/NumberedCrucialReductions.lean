import ImpDichotomy.CSP.MinimalNonlinearCounterexamples
import ImpDichotomy.CSP.InitialExpandedCoverIrreducibility
import ImpDichotomy.CSP.NumberedCoverStrategies
import ImpDichotomy.CSP.NumberedMinimalCoverFamilies

/-! # Actual numbered crucial countermodels and their reduction data

Every copied domain is the literal original domain at the actual parent.
Minimality, one-consistency, nonemptiness, ambient satisfiability, cycle
consistency, irreducibility and the nonincreasing original domain profile
are all derived. No connected-component existence premise is used here.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}

noncomputable def NormalizedExpandedCover.numberedCopiedDomains
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (B : ClosedDomains (X := Fin n) w) :
    ClosedDomains (X := Fin (Fintype.card C.Variables)) w :=
  B.copy (fun y => (C.numberedParent y).val)

theorem NormalizedExpandedCover.numbered_copied_minimal
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T) :
    IsMinimalReductionOfType C.numberedSystem.toScoped kind
      (C.numberedCopiedDomains A) (C.numberedCopiedDomains T) :=
  hmin.copy (fun y => (C.numberedParent y).val) (fun y _ => (C.numberedParent y).property)

theorem NormalizedExpandedCover.numbered_copied_nonempty
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (hne : (P.withDomains T.domains).NonemptyDomains) :
    ∀ y,((C.numberedCopiedDomains T).domains y).Nonempty :=
  fun y => hne (C.numberedParent y).val (C.numberedParent y).property

theorem NormalizedExpandedCover.numbered_copied_oneConsistent
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (hAT : A.subset T) (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent) :
    C.numberedSystem.IsOneConsistentOn
      (fun y => (C.numberedCopiedDomains A).relative (C.numberedCopiedDomains T) y) := by
  have hneRel : ∀ x : P.vars,(A.relative T x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨⟨a,hAT x.val ha⟩,ha⟩
  exact C.numbered_cover.oneConsistentOn (P.domainSystem_scope_injective A)
    (fun x => A.relative T x.val) hneRel (P.domainSystem_oneConsistentOn A T hAT hone)

theorem NormalizedExpandedCover.numbered_ambient_solution
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (hA : A.domains=P.domains) (hsat : P.Solutions.Nonempty) :
    C.numberedSystem.Solutions.Nonempty := by
  obtain ⟨φ,hφ⟩ := hsat
  let a : ∀ x : P.vars,(A.domains x.val : Set D) := fun x => ⟨φ x,by rw [hA]; exact hφ.1 x⟩
  have ha : a∈(P.domainSystem A).Solutions := (P.domainSystem_constraints_iff A a).mpr hφ.2
  exact ⟨fun y => a (C.numberedParent y),C.numbered_cover.solution_pullback ha⟩

theorem NormalizedExpandedCover.numbered_cycle_irreducible
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (hA : A.domains=P.domains) (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsat : P.Solutions.Nonempty) :
    C.numberedSystem.IsPathCycleConsistent ∧ C.numberedSystem.toScoped.IsIrreducible := by
  obtain ⟨φ,hφ⟩ := hsat
  have hne : P.NonemptyDomains := fun x hx => ⟨φ ⟨x,hx⟩,hφ.1 _⟩
  let S := P.initialStrategy A hA hcycle.oneConsistent hne (nullaryFeasible_of_solution hφ)
  exact ⟨S.expandedCover_pathCycle hcycle C.numberedParent C.numberedSystem C.numbered_cover,
    P.numbered_expandedCover_irreducible A hA hcycle hirr hne (nullaryFeasible_of_solution hφ) C⟩

theorem NormalizedExpandedCover.numbered_ambient_rank_le
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A)) :
    DomainProfile.domainRank C.numberedSystem.toScoped.vars (C.numberedCopiedDomains A).domains ≤
      DomainProfile.domainRank P.vars A.domains := by
  exact DomainProfile.domainRank_reindex_le P.vars Finset.univ
    (fun y => (C.numberedParent y).val) A.domains (fun y _ => (C.numberedParent y).property)

theorem NormalizedExpandedCover.numbered_copied_crucial
    (C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A))
    (hcr : C.system.IsCrucial (fun y => P.domainOperations A (C.parent y))
      (fun y => A.relative T (C.parent y).val)) :
    C.numberedSystem.IsCrucial (fun y => (C.numberedCopiedDomains A).operation y)
      (fun y => (C.numberedCopiedDomains A).relative (C.numberedCopiedDomains T) y) :=
  C.numbered_crucial (fun x => A.relative T x.val) hcr

end ImpDichotomy.CSP.Heterogeneous

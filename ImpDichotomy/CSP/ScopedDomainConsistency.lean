import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.NativeDomainRestrictions

/-! # Actual scoped current-domain supports in their native domain system -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D}

theorem domainSystem_oneConsistentOn (P : ScopedInstance X D)
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B)
    (hone : (P.withDomains B.domains).IsOneConsistent) :
    (P.domainSystem A).IsOneConsistentOn (fun x => A.relative B x.val) := by
  intro j i a ha
  obtain ⟨f, hf, hdom, hfi⟩ := hone _ (List.get_mem _ j) i a.val ha
  let t : ∀ q : (P.domainSystem A).constraint j |>.Index,
      (A.domains (((P.domainSystem A).constraint j).scope q).val : Set D) :=
    fun q => ⟨f q, hBA q.val (hdom q)⟩
  refine ⟨t, hf, ?_, fun q => hdom q, Subtype.ext hfi⟩
  exact ((P.domainSystem A).constraint j).coherentTuple_of_scope_injective
    (P.domainSystem_scope_injective A j) t

theorem domainSystem_rowsOn (P : ScopedInstance X D) [Fintype D]
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) (hnull : P.NullaryFeasible) :
    ∀ j, ∃ t ∈ ((P.domainSystem A).constraint j).relation,
      ((P.domainSystem A).constraint j).CoherentTuple t ∧
      ∀ q, t q ∈ A.relative B (((P.domainSystem A).constraint j).scope q).val := by
  intro j
  obtain ⟨f, hf⟩ := admissibleTable_nonempty_of_oneConsistent hone hne hnull _ (List.get_mem _ j)
  obtain ⟨hf, hdom⟩ := (ScopedConstraint.mem_admissibleTable _ B.domains f).mp hf
  let t : ∀ q : (P.domainSystem A).constraint j |>.Index,
      (A.domains (((P.domainSystem A).constraint j).scope q).val : Set D) :=
    fun q => ⟨f q, hBA q.val (hdom q)⟩
  exact ⟨t, hf, ((P.domainSystem A).constraint j).coherentTuple_of_scope_injective
    (P.domainSystem_scope_injective A j) t, fun q => hdom q⟩

end ImpDichotomy.CSP.ScopedInstance

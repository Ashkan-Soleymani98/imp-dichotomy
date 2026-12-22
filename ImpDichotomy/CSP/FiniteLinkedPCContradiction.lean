import ImpDichotomy.CSP.FinitePCReplacementContradiction
import ImpDichotomy.CSP.LinkedConnectedSelections

/-! # The PC contradiction on literal finite numbered or composed covers -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem false_of_finite_linked_selection_minimalPC (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hconstraints : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y∈P.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (seed : MinimalPCReductionIndex P (S.stages (Fin.last S.length)))
    (C : FiniteExpandedCover (P.domainSystem (S.stages (Fin.last S.length)))
      (P.domainOperations (S.stages (Fin.last S.length))))
    [∀ j,DecidableEq (C.system.constraint j).Index]
    (hinj : ∀ j,Function.Injective (C.system.constraint j).scope)
    (hall : ∀ i,C.system.restrictedSolutions (fun y =>
      P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y))=∅ →
      C.system.IsCrucial (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y))
        (fun y => P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)))
    (hunsat : C.system.restrictedSolutions (fun y =>
      P.minimalPCDomains (S.stages (Fin.last S.length)) seed (C.parent y))=∅)
    (hpath : C.system.IsPathCycleConsistent)
    (L : LinkedConnectedSelection C.system
      (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y)))
    (hsat : C.system.Solutions.Nonempty) : False := by
  classical
  let j : Fin L.count := ⟨0,L.positive⟩
  obtain ⟨a,ha⟩ := hsat
  have hindex : Nonempty (C.system.constraint (L.indices j)).Index :=
    (C.system.constraint (L.indices j)).index_nonempty_of_relation_nonempty_proper
      ⟨_,ha (L.indices j)⟩ (L.forks.critical j).meet_irreducible.proper
  let i := Classical.choice hindex
  obtain ⟨p,hp,hid,ζ,hζ,hstrict,hzero⟩ :=
    L.forks.exists_parent_prime_extension_of_linked_selection L.indices hpath L.connected L.linked j i
      (restrictedOperation_isSpecialWeakNearUnanimity
        ((S.stages (Fin.last S.length)).closed
          (C.parent ((C.system.constraint (L.indices j)).scope i)).val) hw) hr
  exact S.false_of_finite_minimalPC_primeReplacement hw hr hconstraints hcycle hno seed C hinj hall hunsat
    (L.indices j) hp hid hζ hstrict hzero ⟨a,ha⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

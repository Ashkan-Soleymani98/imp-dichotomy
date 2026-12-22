import ImpDichotomy.CSP.LinkedComponentNonlinearContradiction
import ImpDichotomy.CSP.MinimalPCReplacementContradiction

/-! # The minimal-PC final contradiction from an actual component -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n l : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem false_of_linked_component_minimalPC (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y ∈ P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (seed : MinimalPCReductionIndex P (S.stages (Fin.last S.length)))
    (C : NormalizedExpandedCover (P.domainSystem (S.stages (Fin.last S.length)))
      (P.domainOperations (S.stages (Fin.last S.length))))
    (hall : ∀ i, C.system.restrictedSolutions (fun y =>
        P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)) = ∅ →
      C.system.IsCrucial (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y))
        (fun y => P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)))
    (hunsat : C.system.restrictedSolutions (fun y =>
      P.minimalPCDomains (S.stages (Fin.last S.length)) seed (C.parent y)) = ∅)
    (hpath : C.system.IsPathCycleConsistent)
    (indices : Fin l → Fin C.count) (hl : 0 < l)
    (F : ForkData (C.system.selectConstraints indices)
      (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y)))
    (hconnected : F.IsConnected) (hlinked : (C.system.selectConstraints indices).IsLinked)
    (hsat : C.system.Solutions.Nonempty) : False := by
  classical
  let j : Fin l := ⟨0, hl⟩
  obtain ⟨a, ha⟩ := hsat
  have hindex : Nonempty (C.system.constraint (indices j)).Index :=
    (C.system.constraint (indices j)).index_nonempty_of_relation_nonempty_proper
      ⟨_, ha (indices j)⟩ (F.critical j).meet_irreducible.proper
  let i := Classical.choice hindex
  obtain ⟨p, hp, hid, ζ, hζ, hstrict, hzero⟩ :=
    F.exists_parent_prime_extension_of_linked_selection indices hpath hconnected hlinked j i
      (restrictedOperation_isSpecialWeakNearUnanimity
        ((S.stages (Fin.last S.length)).closed
          (C.parent ((C.system.constraint (indices j)).scope i)).val) hw) hr
  exact S.false_of_minimalPC_primeReplacement hw hr hconstraints hcycle hno seed C hall hunsat
    (indices j) hp hid hζ hstrict hzero ⟨a, ha⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

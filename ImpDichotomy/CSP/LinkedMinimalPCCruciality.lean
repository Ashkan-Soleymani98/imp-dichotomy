import ImpDichotomy.CSP.LinkedNonlinearCruciality
import ImpDichotomy.CSP.MinimalPCReplacementContradiction

/-!
# The linked connected minimal-PC case of Zhuk 9.7

The actual linked connected ForkData constructs the strict prime relation;
the actual minimal-PC family constructs its coordinate certificates. No
bridge, prime relation, quotient-surjectivity, or solution-fiber premise
remains in this instance-level consequence.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem false_of_linked_connected_minimalPC (S : ReductionStrategy P w)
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
    (F : ForkData C.system (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y)))
    (hpath : C.system.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hlinked : C.system.IsLinked) (hsat : C.system.Solutions.Nonempty) : False := by
  classical
  have hcr := hall seed hunsat
  let selected : Fin C.count := Classical.choice hcr.nonempty
  obtain ⟨a, ha⟩ := hsat
  have hindex : Nonempty (C.system.constraint selected).Index :=
    (C.system.constraint selected).index_nonempty_of_relation_nonempty_proper
      ⟨_, ha selected⟩ (F.critical selected).meet_irreducible.proper
  let i := Classical.choice hindex
  obtain ⟨p, hp, hid, ζ, hζ, hstrict, hzero⟩ :=
    F.exists_prime_constraint_extension_of_linked hpath hconnected hlinked selected i
      (restrictedOperation_isSpecialWeakNearUnanimity
        ((S.stages (Fin.last S.length)).closed
          (C.parent ((C.system.constraint selected).scope i)).val) hw) hr
  exact S.false_of_minimalPC_primeReplacement hw hr hconstraints hcycle hno seed C hall hunsat
    selected hp hid hζ hstrict hzero ⟨a, ha⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

import ImpDichotomy.CSP.PCReplacementCoordinates

/-! # The actual PC replacement argument on arbitrary finite injective-scope covers

Numbering and composing covers retain their literal argument types. The
proof only needs compatibility, the actual parent map, simultaneous
cruciality, and injectivity of each actual scope. Physical normal-form
argument types are not required. No new preservation principle is added.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D K : Type} [Fintype D] [DecidableEq D] [Zero K] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem finite_replacement_hits_every_PC_quotient_class (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y ∈ P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (seed : MinimalPCReductionIndex P (S.stages (Fin.last S.length)))
    (C : FiniteExpandedCover (P.domainSystem (S.stages (Fin.last S.length)))
      (P.domainOperations (S.stages (Fin.last S.length))))
    [∀ j, DecidableEq (C.system.constraint j).Index]
    (hinj : ∀ j, Function.Injective (C.system.constraint j).scope)
    (hall : ∀ i, C.system.restrictedSolutions (fun y =>
        P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)) = ∅ →
      C.system.IsCrucial (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y))
        (fun y => P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)))
    (selected : Fin C.count) {u : (Fin r → K) → K}
    {ζ : Set (((i : (C.system.constraint selected).Index) →
      ((S.stages (Fin.last S.length)).domains
        ((C.parent ((C.system.constraint selected).scope i)).val) : Set D)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation
      (fun i => P.domainOperations (S.stages (Fin.last S.length))
        (C.parent ((C.system.constraint selected).scope i)))) u ζ)
    (hstrict : (C.system.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (C.system.constraint selected).relation)
    (y : C.Variables)
    (c : OperationCongruence (P.domainOperations (S.stages (Fin.last S.length)) (C.parent y)))
    (hc : IsPCCongruence c) (q : Quotient c.setoid) :
    ∃ a, ∃ z : K, extendAssignment a z ∈ (primeReplacement C.system selected ζ).Solutions ∧
      c.quotientHom (a y) = q := by
  let A₀ := S.stages (Fin.last S.length)
  obtain ⟨i, hclass⟩ := S.minimalPC_family_below_class hw hr hconstraints hcycle hno seed
    (C.parent y).val (C.parent y).property c hc q
  obtain ⟨a, ha, z, hsol⟩ := C.system.replacement_meets_every_reduction
    (fun z => P.domainOperations A₀ (C.parent z))
    (fun i z => P.minimalPCDomains A₀ i (C.parent z))
    (fun i z => P.minimalPCDomains_nonempty A₀ i (C.parent z)) hall selected
    (hinj selected) hζ hstrict hzero i
  exact ⟨a, z, hsol, hclass (a y) (ha y)⟩

theorem finite_minimalPC_restrict_to_replacement_coordinate (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y ∈ P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (seed : MinimalPCReductionIndex P (S.stages (Fin.last S.length)))
    (C : FiniteExpandedCover (P.domainSystem (S.stages (Fin.last S.length)))
      (P.domainOperations (S.stages (Fin.last S.length))))
    [∀ j, DecidableEq (C.system.constraint j).Index]
    (hinj : ∀ j, Function.Injective (C.system.constraint j).scope)
    (hall : ∀ i, C.system.restrictedSolutions (fun y =>
        P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)) = ∅ →
      C.system.IsCrucial (fun y => P.domainOperations (S.stages (Fin.last S.length)) (C.parent y))
        (fun y => P.minimalPCDomains (S.stages (Fin.last S.length)) i (C.parent y)))
    (selected : Fin C.count) {u : (Fin r → K) → K}
    {ζ : Set (((i : (C.system.constraint selected).Index) →
      ((S.stages (Fin.last S.length)).domains
        ((C.parent ((C.system.constraint selected).scope i)).val) : Set D)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation
      (fun i => P.domainOperations (S.stages (Fin.last S.length))
        (C.parent ((C.system.constraint selected).scope i)))) u ζ)
    (hstrict : (C.system.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (C.system.constraint selected).relation)
    (y : C.Variables) :
    IsPCSubuniverse
      (restrictedOperation (replacementCoordinateSet_closed C.system selected
        (fun z => P.domainOperations (S.stages (Fin.last S.length)) (C.parent z))
        C.compatible hζ y))
      {d : replacementCoordinateSet C.system selected ζ y |
        d.val ∈ P.minimalPCDomains (S.stages (Fin.last S.length)) seed (C.parent y)} := by
  let A₀ := S.stages (Fin.last S.length)
  have hPC : IsPCSubuniverse (P.domainOperations A₀ (C.parent y))
      (P.minimalPCDomains A₀ seed (C.parent y)) :=
    (seed.property.1.1.2 (C.parent y).val (C.parent y).property).2.2
  apply hPC.restrict_of_pc_quotients_surjective
    (restrictedOperation_isSpecialWeakNearUnanimity (A₀.closed (C.parent y).val) hw)
    (replacementCoordinateSet_closed C.system selected _ C.compatible hζ y)
  intro c hc q
  obtain ⟨a, z, hsol, haq⟩ := S.finite_replacement_hits_every_PC_quotient_class hw hr hconstraints hcycle
    hno seed C hinj hall selected hζ hstrict hzero y c hc q
  exact ⟨⟨a y, a, z, hsol, rfl⟩, haq⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy


import ImpDichotomy.CSP.FinitePCReplacementCoordinates
import ImpDichotomy.CSP.PrimeReplacementContradiction

/-!
# The finite injective-scope minimal-PC final contradiction in Zhuk 9.7

All PC quotient surjectivity hypotheses on replacement-coordinate images
are discharged by the finite family of actual minimal PC reductions and
the checked 9.2/9.3 constructions. This does not assume that PC structure
restricts to an arbitrary subalgebra.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r p : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem false_of_finite_minimalPC_primeReplacement (S : ReductionStrategy P w)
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
    (hunsat : C.system.restrictedSolutions (fun y =>
      P.minimalPCDomains (S.stages (Fin.last S.length)) seed (C.parent y)) = ∅)
    (selected : Fin C.count) (hp : p.Prime)
    (hid : IsIdempotent (sumOperation (G := ZMod p) (k := r)))
    {ζ : Set (((i : (C.system.constraint selected).Index) →
      ((S.stages (Fin.last S.length)).domains
        ((C.parent ((C.system.constraint selected).scope i)).val) : Set D)) × ZMod p)}
    (hζ : CompatibleRelation (Relations.productOperation
      (fun i => P.domainOperations (S.stages (Fin.last S.length))
        (C.parent ((C.system.constraint selected).scope i))))
      (sumOperation (G := ZMod p) (k := r)) ζ)
    (hstrict : (C.system.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (C.system.constraint selected).relation)
    (hsat : C.system.Solutions.Nonempty) : False := by
  classical
  let A₀ := S.stages (Fin.last S.length)
  have hcr := (hall seed hunsat).constraint selected
  exact hcr.false_of_nonlinear_primeReplacement
    (fun y => P.minimalPCDomains_nonempty A₀ seed (C.parent y)) C.compatible
    (hinj selected)
    (fun y => restrictedOperation_isSpecialWeakNearUnanimity
      (A₀.closed (C.parent y).val) hw)
    hr hp hid hζ hstrict hzero hsat (by decide : ReductionKind.pc ≠ .linear)
    (fun y => S.finite_minimalPC_restrict_to_replacement_coordinate hw hr hconstraints hcycle hno
      seed C hinj hall selected hζ hstrict hzero y)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy


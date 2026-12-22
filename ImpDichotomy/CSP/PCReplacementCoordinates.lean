import ImpDichotomy.CSP.MinimalPCFamilies
import ImpDichotomy.CSP.PCRestrictions

/-!
# Actual PC quotient surjectivity in the replacement solution projection

The finite minimal-PC family is proved to contain a member inside every
PC congruence class by the actual 9.2/9.3 theorems. Simultaneous cruciality
and the actual strict replacement construct an extended solution in that
member. Consequently every PC quotient remains onto on each old-coordinate
projection of the extended solution relation. The final restriction keeps
the literal finite PC-congruence-class presentation. This is the missing
PC-specific step of Zhuk 9.7, lines 2412–2414.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X K : Type} {A : X → Type} {m k : ℕ}

def replacementCoordinateSet (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)) (x : X) : Set (A x) :=
  {d | ∃ a : ∀ y, A y, ∃ z : K,
    extendAssignment a z ∈ (primeReplacement P selected ζ).Solutions ∧ a x = d}

theorem replacementCoordinateSet_closed (P : System X A m) (selected : Fin m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w)
    {u : (Fin k → K) → K}
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ)
    (x : X) : IsSubuniverse (w x) (replacementCoordinateSet P selected ζ x) := by
  classical
  intro args hargs
  choose a z hsol hcoord using hargs
  let a' : ∀ y, A y := fun y => w y (fun q => a q y)
  have hclosed := System.solutions_closed (primeReplacement_preserved selected hP hζ)
  have hsol' := hclosed (fun q => extendAssignment (a q) (z q)) hsol
  have heq : Relations.productOperation (extendedOperations w u)
      (fun q => extendAssignment (a q) (z q)) = extendAssignment a' (u z) := by
    funext y
    cases y <;> rfl
  rw [heq] at hsol'
  exact ⟨a', u z, hsol', congrArg (w x) (funext hcoord)⟩

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D K : Type} [Fintype D] [DecidableEq D] [Zero K] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem replacement_hits_every_PC_quotient_class (S : ReductionStrategy P w)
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
    (C.normalized.scope_injective selected) hζ hstrict hzero i
  exact ⟨a, z, hsol, hclass (a y) (ha y)⟩

theorem minimalPC_restrict_to_replacement_coordinate (S : ReductionStrategy P w)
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
  obtain ⟨a, z, hsol, haq⟩ := S.replacement_hits_every_PC_quotient_class hw hr hconstraints hcycle
    hno seed C hall selected hζ hstrict hzero y c hc q
  exact ⟨⟨a y, a, z, hsol, rfl⟩, haq⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

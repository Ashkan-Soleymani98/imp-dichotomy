import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.MinimalNonlinearReduction
import ImpDichotomy.CSP.NextCentralPCAt

/-!
# The actual finite family of supported minimal PC reductions

The index stores actual finite closed domains, coordinatewise minimality,
one-consistency, and nonemptiness. Finiteness follows from the literal
finite domain-function space. The checked next-reduction and minimality
theorems construct a family member below every nonempty PC congruence
class. This supplies the class-coverage fact used at Zhuk 9.7, line 2413.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

instance closedDomains_finite : Finite (ClosedDomains (X := X) w) := by
  apply Finite.of_injective (fun B : ClosedDomains (X := X) w => B.domains)
  intro B C h
  cases B
  cases C
  cases h
  rfl

abbrev MinimalPCReductionIndex (P : ScopedInstance X D) (A : ClosedDomains (X := X) w) :=
  {B : ClosedDomains (X := X) w // IsMinimalReductionOfType P .pc A B ∧
    (P.withDomains B.domains).IsOneConsistent ∧ (P.withDomains B.domains).NonemptyDomains}

noncomputable instance minimalPCReductionIndex_fintype (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) : Fintype (MinimalPCReductionIndex P A) := Fintype.ofFinite _

def minimalPCDomains (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (i : MinimalPCReductionIndex P A) (x : P.vars) : Set (A.domains x.val : Set D) :=
  A.relative i.val x.val

theorem minimalPCDomains_nonempty (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (i : MinimalPCReductionIndex P A) (x : P.vars) : (P.minimalPCDomains A i x).Nonempty := by
  obtain ⟨a, ha⟩ := i.property.2.2 x.val x.property
  exact ⟨⟨a, i.property.1.1.1 x.val ha⟩, ha⟩

theorem exists_simultaneous_minimalPC_cover (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (hconstraints : ∀ c ∈ P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hunsat : ∃ i : MinimalPCReductionIndex P A, (P.withDomains i.val.domains).Solutions = ∅) :
    ∃ C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A),
      0 < C.toFinite.unsatCount (P.minimalPCDomains A) ∧
      (∀ F : FiniteExpandedCover (P.domainSystem A) (P.domainOperations A),
        0 < F.unsatCount (P.minimalPCDomains A) →
          C.toFinite.unsatCount (P.minimalPCDomains A) ≤ F.unsatCount (P.minimalPCDomains A)) ∧
      ∀ i, C.system.restrictedSolutions (fun y => P.minimalPCDomains A i (C.parent y)) = ∅ →
        C.system.IsCrucial (fun y => P.domainOperations A (C.parent y))
          (fun y => P.minimalPCDomains A i (C.parent y)) := by
  classical
  letI : Fintype (MinimalPCReductionIndex P A) := Fintype.ofFinite _
  apply exists_simultaneously_crucial_cover (P.minimalPCDomains A) (P.minimalPCDomains_nonempty A)
    (P.domainSystem_compatible A hconstraints)
  obtain ⟨i, hi⟩ := hunsat
  refine ⟨i, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro a ha
  have hraw := (P.domainSystem_restrictedSolutions_iff A i.val a).mp ha
  exact (Eq.to_iff (congrArg (fun S => (fun x => (a x).val) ∈ S) hi)).mp hraw

end ImpDichotomy.CSP.ScopedInstance

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem minimalPC_family_below_class (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y ∈ P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (seed : MinimalPCReductionIndex P (S.stages (Fin.last S.length)))
    (x : Fin n) (hx : x ∈ P.vars)
    (c : OperationCongruence ((S.stages (Fin.last S.length)).operation x))
    (hc : IsPCCongruence c) (q : Quotient c.setoid) :
    ∃ i : MinimalPCReductionIndex P (S.stages (Fin.last S.length)),
      ∀ a ∈ (S.stages (Fin.last S.length)).relative i.val x, c.quotientHom a = q := by
  classical
  let A := S.stages (Fin.last S.length)
  let C : Set (A.domains x : Set D) := {a | c.setoid.r q.out a}
  have hC : IsPCSubuniverse (A.operation x) C := hc.class_isPCSubuniverse q.out
  have hCne : C.Nonempty := ⟨q.out, c.setoid.refl _⟩
  have hquot : ∀ a ∈ C, c.quotientHom a = q := by
    intro a ha
    exact (Quotient.sound (c.setoid.symm ha)).trans (Quotient.out_eq q)
  by_cases hfull : C = Set.univ
  · exact ⟨seed, fun a _ => hquot a (hfull.symm ▸ Set.mem_univ _)⟩
  · obtain ⟨G, hGtype, hGs, hGne, _, hGC⟩ := S.exists_next_pc_at hw hr hconstraints hcycle
      hno x hx C hC hCne hfull
    obtain ⟨B, hBG, hBmin, hBs, hBne⟩ := S.exists_minimal_nonlinear_reduction hw hr
      hconstraints hcycle G hGtype hGs hGne (by decide : ReductionKind.pc ≠ .linear)
    refine ⟨⟨B, hBmin, hBs, hBne⟩, ?_⟩
    intro a ha
    obtain ⟨b, hbC, hba⟩ := hGC a.val (hBG x ha)
    have heq : b = a := Subtype.ext hba
    exact hquot a (heq ▸ hbC)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

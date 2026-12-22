import ImpDichotomy.CSP.MinimalNonlinearCounterexamples
import ImpDichotomy.CSP.MinimalPCFamilies
import ImpDichotomy.CSP.SurjectiveSimultaneousCovers

/-! # Actual original counterexamples and globally attained PC covers -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}

theorem original_unsat_of_restricted_cover_unsat
    (C : FiniteExpandedCover (P.domainSystem A) (P.domainOperations A)) (hAT : A.subset T)
    (hzero : C.system.restrictedSolutions (fun y => A.relative T (C.parent y).val)=∅) :
    (P.withDomains T.domains).Solutions=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro φ hφ
  let a : ∀ x : P.vars,(A.domains x.val : Set D) := fun x => ⟨φ x,hAT x.val (hφ.1 x)⟩
  have ha : a∈(P.domainSystem A).Solutions := (P.domainSystem_constraints_iff A a).mpr hφ.2
  have hC : (fun y => a (C.parent y))∈C.system.restrictedSolutions
      (fun y => A.relative T (C.parent y).val) :=
    ⟨C.covering.solution_pullback ha,fun y => hφ.1 (C.parent y)⟩
  exact (show (fun y => a (C.parent y))∉(∅ : Set (∀ y,(A.domains (C.parent y).val : Set D)))
    from fun h => h) (hzero ▸ hC)

theorem proper_of_sat_and_unsat_restriction (hA : A.domains=P.domains)
    (hsat : P.Solutions.Nonempty) (hzero : (P.withDomains T.domains).Solutions=∅) :
    IsProperReduction P A T := by
  obtain ⟨φ,hφ⟩ := hsat
  by_contra hnot
  have hφT : φ∈(P.withDomains T.domains).Solutions := by
    refine ⟨?_,hφ.2⟩
    intro x
    have heq : T.domains x.val=A.domains x.val := by
      by_contra h
      exact hnot ⟨x.val,x.property,h⟩
    change φ x∈T.domains x.val
    rw [heq,hA]
    exact hφ.1 x
  exact (show φ∉(∅ : Set (P.vars → D)) from fun h => h) (hzero ▸ hφT)

theorem exists_surjective_simultaneous_minimalPC_cover
    (P : ScopedInstance (Fin n) D) (A : ClosedDomains (X := Fin n) w)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hunsat : ∃ i : MinimalPCReductionIndex P A,(P.withDomains i.val.domains).Solutions=∅) :
    ∃ C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A),
      Function.Surjective C.parent ∧ 0<C.toFinite.unsatCount (P.minimalPCDomains A) ∧
      (∀ F : FiniteExpandedCover (P.domainSystem A) (P.domainOperations A),
        0<F.unsatCount (P.minimalPCDomains A) →
          C.toFinite.unsatCount (P.minimalPCDomains A)≤F.unsatCount (P.minimalPCDomains A)) ∧
      ∀ i,C.system.restrictedSolutions (fun y => P.minimalPCDomains A i (C.parent y))=∅ →
        C.system.IsCrucial (fun y => P.domainOperations A (C.parent y))
          (fun y => P.minimalPCDomains A i (C.parent y)) := by
  obtain ⟨C,hpos,_,_⟩ := P.exists_simultaneous_minimalPC_cover A htables hunsat
  exact exists_surjective_simultaneously_crucial_cover_from_seed
    (P.minimalPCDomains A) (P.minimalPCDomains_nonempty A) C.toFinite hpos

end ImpDichotomy.CSP.ScopedInstance

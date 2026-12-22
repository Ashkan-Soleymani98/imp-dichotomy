import ImpDichotomy.CSP.MinimalNonlinearReduction
import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.MinimalDomainProfiles
import ImpDichotomy.CSP.NativeCrucialEquivalences
import ImpDichotomy.CSP.ScopedDomainSystems

/-! # Actual minimal nonlinear counterexamples at a strictly smaller final rank

Start with an actual satisfiable ambient instance and an unsatisfiable
nonlinear one-consistent restriction. The proved 9.3 refinement gives a
literal minimal restriction inside it. Ambient satisfiability forces its
properness, hence the exact final domain-profile rank strictly decreases.
The actual finite T1 construction supplies a normalized crucial cover;
this does not supply or assume a connected-component existence theorem.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem HasReductionType.exists_minimal_unsat_refinement
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hred : HasReductionType P kind A B) (hkind : kind≠.linear)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hsat : P.Solutions.Nonempty)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hunsat : (P.withDomains B.domains).Solutions=∅) :
    ∃ T : ClosedDomains (X := Fin n) w,
      (∀ x,T.domains x⊆B.domains x) ∧ IsMinimalReductionOfType P kind A T ∧
      (P.withDomains T.domains).IsOneConsistent ∧ (P.withDomains T.domains).NonemptyDomains ∧
      (P.withDomains T.domains).Solutions=∅ ∧ IsProperReduction P A T ∧
      DomainProfile.domainRank P.vars T.domains < DomainProfile.domainRank P.vars A.domains := by
  classical
  obtain ⟨φ,hφ⟩ := hsat
  have hNE : P.NonemptyDomains := fun x hx => ⟨φ ⟨x,hx⟩,hφ.1 _⟩
  let S := P.initialStrategy A hA hcycle.oneConsistent hNE (nullaryFeasible_of_solution hφ)
  obtain ⟨T,hTB,hmin,honeT,hneT⟩ := S.exists_minimal_nonlinear_reduction hw hr htables hcycle
    B hred hone hne hkind
  have hzero : (P.withDomains T.domains).Solutions=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have haB : a∈(P.withDomains B.domains).Solutions := ⟨fun x => hTB x.val (ha.1 x),ha.2⟩
    exact (show a∉(∅ : Set (P.vars → D)) from fun h => h) (hunsat ▸ haB)
  have hproper : IsProperReduction P A T := by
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
  exact ⟨T,hTB,hmin,honeT,hneT,hzero,hproper,hmin.domainRank_lt hproper hw hr⟩

theorem exists_normalized_crucial_cover_of_unsat
    {P : ScopedInstance (Fin n) D} {A T : ClosedDomains (X := Fin n) w}
    (hAT : A.subset T)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hunsat : (P.withDomains T.domains).Solutions=∅) :
    ∃ C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A),
      Function.Surjective C.parent ∧
      C.system.IsCrucial (fun y => P.domainOperations A (C.parent y))
        (fun y => A.relative T (C.parent y).val) := by
  classical
  let E := fun x : P.vars => A.relative T x.val
  have hE : ∀ x,(E x).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨⟨a,hAT x.val ha⟩,ha⟩
  have hzero : (P.domainSystem A).restrictedSolutions E=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have h := (P.domainSystem_restrictedSolutions_iff A T a).mp ha
    exact (show (fun x => (a x).val)∉(∅ : Set (P.vars → D)) from fun h => h) (hunsat ▸ h)
  obtain ⟨l,Q,hcover,hcr,hcompat⟩ := (P.domainSystem A).exists_crucial_expanded
    (P.domainOperations A) (P.domainSystem_compatible A htables) E hE hzero
  let C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A) := {
    Variables := P.vars
    finite := inferInstance
    decidableEq := inferInstance
    parent := id
    count := l
    normalized := Q
    covering := hcover
    compatible := hcompat
  }
  exact ⟨C,Function.surjective_id,hcr⟩

end ImpDichotomy.CSP.ScopedInstance

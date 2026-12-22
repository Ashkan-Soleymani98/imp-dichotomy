import ImpDichotomy.Complexity.WeakerCoordinateSupportCorrectness

/-! # Closed supports, original solution preservation and exact all-weaker subdirectness -/

namespace ImpDichotomy.Complexity.WeakerCoordinateSupportMachine

open Algorithm Algebra LocalWeakeningMachine CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem scoped_solutions_closed (Q : CSP.ScopedInstance (Fin n) D)
    (hdomains : ∀x,IsSubuniverse w (Q.domains x : Set D))
    (htables : ∀c∈Q.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D))) :
    IsSubuniverse (powerOperation w) Q.Solutions := by
  intro rows hrows
  refine ⟨fun x => hdomains x.val (fun i => rows i x) (fun i => (hrows i).1 x),?_⟩
  intro c hc
  exact htables c hc (fun i x => rows i ⟨x.val,Q.scopes_subset c hc x.property⟩)
    (fun i => (hrows i).2 c hc)

theorem values_subset_of_correct (Q : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (x : Q.vars)
    (hcorrect : ∀v,v∈values solve (x.val.val,raw) ↔ ∃φ,φ∈Q.Solutions ∧ φ x=v) :
    values solve (x.val.val,raw)⊆Q.domains x.val := by
  intro v hv
  obtain ⟨φ,hφ,rfl⟩ := (hcorrect v).mp hv
  exact hφ.1 x

theorem values_closed_of_correct (Q : CSP.ScopedInstance (Fin n) D)
    (hdomains : ∀x,IsSubuniverse w (Q.domains x : Set D))
    (htables : ∀c∈Q.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)))
    (raw : ScopedInstanceMachine.Data (D := D))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (x : Q.vars)
    (hcorrect : ∀v,v∈values solve (x.val.val,raw) ↔ ∃φ,φ∈Q.Solutions ∧ φ x=v) :
    IsSubuniverse w (values solve (x.val.val,raw) : Set D) := by
  intro rows hrows
  choose φ hφ heq using fun i => (hcorrect (rows i)).mp (hrows i)
  apply (hcorrect _).mpr
  refine ⟨powerOperation w φ,scoped_solutions_closed Q hdomains htables φ hφ,?_⟩
  exact congrArg w (funext heq)

theorem allWeaker_subdirect_iff_supports (P : CSP.ScopedInstance (Fin n) D)
    (hcard : P.BoundedArity R) (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (hne : ∀x : P.vars,(A.domains x.val).Nonempty)
    (raw : ScopedInstanceMachine.Data (D := D))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hcorrect : ∀(x : P.vars) v,v∈values solve (x.val.val,raw) ↔
      ∃φ,φ∈(strictInstance w P hcard A.domains).Solutions ∧ φ x=v) :
    CSP.Relations.IsSubdirectRelation ((P.domainSystem A).solutionsAfterAllWeakenings (P.domainOperations A)) ↔
      ∀x : P.vars,values solve (x.val.val,raw)=A.domains x.val := by
  constructor
  · intro hsub x
    apply Finset.Subset.antisymm
      (values_subset_of_correct (strictInstance w P hcard A.domains) raw solve x (hcorrect x))
    intro v hv
    obtain ⟨a,ha,hax⟩ := hsub x ⟨v,hv⟩
    apply (hcorrect x v).mpr
    refine ⟨fun y => (a y).val,?_,congrArg Subtype.val hax⟩
    exact (strictInstance_solutions_iff P hcard A hne a).mpr ha
  · intro hsupport x v
    obtain ⟨φ,hφ,hx⟩ := (hcorrect x v.val).mp (by
      rw [hsupport x]
      exact v.property)
    let a : ∀y : P.vars,(A.domains y.val : Set D) :=
      fun y => ⟨φ y,hφ.1 y⟩
    exact ⟨a,(strictInstance_solutions_iff P hcard A hne a).mp hφ,Subtype.ext hx⟩

end ImpDichotomy.Complexity.WeakerCoordinateSupportMachine

import ImpDichotomy.CSP.ProjectedPrivateVariables

/-! # Exact solution semantics of the fresh-private projection formula

At every domain family E the original constraints with fresh private
arguments define exactly the conjunction of their E-restricted displayed
projections. This uniformity is essential: restricting an already
projected relation would not enforce E on omitted arguments.
-/

namespace ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

open Algebra Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]
  {P Q : ScopedInstance X D} {B : Domains X D}

def projectedTableAt (S : DomainProjectionSources P Q B) (E : Domains X D)
    (j : Fin Q.constraints.length) : ScopedConstraint X D :=
  (P.constraints.get (S.source j)).project E (S.keep j)

theorem projectedTableAt_scope (S : DomainProjectionSources P Q B) (E : Domains X D)
    (j : Fin Q.constraints.length) :
    (S.projectedTableAt E j).scope = (Q.constraints.get j).scope := by
  have h := congrArg ScopedConstraint.scope (S.projected j)
  exact h

def projectedAt (S : DomainProjectionSources P Q B) (E : Domains X D) : ScopedInstance X D where
  vars := Q.vars
  domains := E
  constraints := List.ofFn (S.projectedTableAt E)
  scopes_subset := by
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    rw [S.projectedTableAt_scope E j]
    exact Q.scopes_subset _ (List.get_mem _ j)

@[simp] theorem projectedAt_original (S : DomainProjectionSources P Q B) :
    S.projectedAt P.domains = S.originalLift := rfl

theorem projectedAt_reduced_constraints (S : DomainProjectionSources P Q B) :
    (S.projectedAt B).constraints = Q.constraints := by
  change List.ofFn (S.projectedTableAt B) = Q.constraints
  have hfun : S.projectedTableAt B = fun j => Q.constraints.get j := funext S.projected
  rw [hfun]
  exact List.ofFn_get _

theorem projectedAt_reduced_solution_iff (S : DomainProjectionSources P Q B)
    (hdom : ∀ x∈Q.vars,Q.domains x=B x) (a : Q.vars → D) :
    a ∈ (S.projectedAt B).Solutions ↔ a ∈ Q.Solutions := by
  have hconstraint : (∀ c hc,(S.projectedAt B).Satisfies a c hc) ↔ ∀ c hc,Q.Satisfies a c hc := by
    constructor <;> intro h c hc
    · exact h c (S.projectedAt_reduced_constraints.symm ▸ hc)
    · exact h c (S.projectedAt_reduced_constraints ▸ hc)
  exact and_congr (forall_congr' (fun x => by
    change (a x∈B x.val) ↔ (a x∈Q.domains x.val)
    rw [hdom x.val x.property])) hconstraint

set_option maxHeartbeats 800000 in
theorem privateRaw_projection_iff (S : DomainProjectionSources P Q B) (E : Domains X D)
    (a : Q.vars → D) :
    (∃ f : S.PrivateVariables → D, f ∈ S.privateRawSystem.Solutions ∧
      (∀ y,f y∈E (S.privateParent y)) ∧ (∀ x,f (.inl x)=a x)) ↔
      a ∈ (S.projectedAt E).Solutions := by
  classical
  constructor
  · rintro ⟨f,hf,hfE,hcommon⟩
    refine ⟨fun x => hcommon x ▸ hfE (.inl x),?_⟩
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    let raw := P.constraints.get (S.source j)
    let row : raw.scope → D := fun i => f (S.privateScope j i)
    have hrow : row ∈ raw.table := hf j
    have hrowE : raw.Admissible E row := by
      intro i
      have h := hfE (S.privateScope j i)
      simpa only [privateParent_scope] using h
    apply (raw.mem_project_table E (S.keep j) _).mpr
    refine ⟨row,hrow,hrowE,?_⟩
    intro v
    have hv : v.val∈(Q.constraints.get j).scope := by
      rw [← S.projectedTableAt_scope E j]
      exact v.property
    have hscope : S.privateScope j ⟨v.val,(Finset.mem_inter.mp v.property).1⟩ =
        .inl ⟨v.val,Q.scopes_subset _ (List.get_mem _ j) hv⟩ := by
      simp only [privateScope,dif_pos hv]
    exact (congrArg f hscope).trans (hcommon _)
  · intro ha
    have hex : ∀ j : Fin Q.constraints.length,
        ∃ row ∈ (P.constraints.get (S.source j)).table,
          (P.constraints.get (S.source j)).Admissible E row ∧
          ∀ v : (S.projectedTableAt E j).scope,
            row ⟨v.val,(Finset.mem_inter.mp v.property).1⟩ =
              a ⟨v.val,(S.projectedAt E).scopes_subset _ (List.mem_ofFn.mpr ⟨j,rfl⟩) v.property⟩ := by
      intro j
      exact ((P.constraints.get (S.source j)).mem_project_table E (S.keep j) _).mp
        (ha.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    choose rows hrows hrowE heq using hex
    let f : S.PrivateVariables → D := Sum.elim a (fun p => rows p.1 p.2.val)
    have hrow (j : Fin Q.constraints.length) (i : (P.constraints.get (S.source j)).scope) :
        f (S.privateScope j i) = rows j i := by
      by_cases hi : i.val∈(Q.constraints.get j).scope
      · have hi' : i.val∈(S.projectedTableAt E j).scope :=
          (S.projectedTableAt_scope E j).symm ▸ hi
        let v : (S.projectedTableAt E j).scope := ⟨i.val,hi'⟩
        have h := heq j v
        simpa only [f,privateScope,dif_pos hi,Sum.elim_inl] using h.symm
      · simp only [f,privateScope,dif_neg hi,Sum.elim_inr]
    refine ⟨f,?_,?_,fun _ => rfl⟩
    · intro j
      change (fun i => f (S.privateScope j i))∈(P.constraints.get (S.source j)).table
      rw [funext (hrow j)]
      exact hrows j
    · intro y
      rcases y with x | ⟨j,i⟩
      · exact ha.1 x
      · exact hrowE j i.val

end ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

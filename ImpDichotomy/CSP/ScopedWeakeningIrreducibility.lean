import ImpDichotomy.CSP.ScopedLocalWeakenings

/-!
# Irreducibility passes to actual local weakening families

For each projected weakened clause we retain the corresponding original
clause projected onto exactly the same scope. This literal projected
subinstance keeps every nullary clause. Its same-scope table enlargement
transfers the three alternatives in the definition of irreducibility.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D]
    {P Q : ScopedInstance X D}

theorem IsWeakeningFamily.exists_projected_counterpart (h : Q.IsWeakeningFamily P) :
    ∃ R : ScopedInstance X D,R.IsProjectedSubinstance P ∧ R.SameScopeTableEnlargement Q := by
  classical
  let Original (d : {c // c∈Q.constraints}) : ScopedConstraint X D :=
    Classical.choose (h.constraint d.val d.property)
  have horiginal (d : {c // c∈Q.constraints}) :
      Original d∈P.constraints ∧ (Original d).IsLocalWeakening d.val P.domains :=
    Classical.choose_spec (h.constraint d.val d.property)
  let projected (d : {c // c∈Q.constraints}) : ScopedConstraint X D :=
    (Original d).project P.domains d.val.scope
  have henlarge (d : {c // c∈Q.constraints}) : (projected d).TableEnlargement d.val :=
    (horiginal d).2.project_table_enlargement
  let R : ScopedInstance X D := {
    vars := Q.vars
    domains := Q.domains
    constraints := Q.constraints.attach.map projected
    scopes_subset := by
      intro c hc
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
      rw [(henlarge d).scope_eq]
      exact Q.scopes_subset d.val d.property
  }
  refine ⟨R,⟨h.vars_subset,fun x hx => (h.domains_eq x hx).symm,?_⟩,
    ⟨rfl,fun _ _ => rfl,?_,?_⟩⟩
  · intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨Original d,(horiginal d).1,d.val.scope,rfl⟩
  · intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨d.val,d.property,henlarge d⟩
  · intro d hd
    let entry : {c // c∈Q.constraints} := ⟨d,hd⟩
    exact ⟨projected entry,List.mem_map.mpr ⟨entry,List.mem_attach _ _,rfl⟩,henlarge entry⟩

theorem IsWeakeningFamily.irreducible (h : Q.IsWeakeningFamily P) (hP : P.IsIrreducible) :
    Q.IsIrreducible := by
  intro R hR
  obtain ⟨original,horiginal,henlarge⟩ := (h.projected hR).exists_projected_counterpart
  exact henlarge.alternatives (hP original horiginal)

end ImpDichotomy.CSP.ScopedInstance

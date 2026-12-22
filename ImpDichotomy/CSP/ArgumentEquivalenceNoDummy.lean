import ImpDichotomy.CSP.CrucialOccurrences

/-! # Genuine coordinates survive actual dependent argument equivalence -/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X : Type} {A : X→Type} (c d : Constraint X A)
    [DecidableEq c.Index] [DecidableEq d.Index]

theorem transportTuple_update_symm (e : c.Index≃d.Index)
    (hscope : ∀i,c.scope i=d.scope (e i)) (a : ∀i,A (c.scope i))
    (j : d.Index) (b : A (c.scope (e.symm j))) :
    c.transportTuple d e hscope (Function.update a (e.symm j) b)=
      Function.update (c.transportTuple d e hscope a) j
        (castValue ((hscope (e.symm j)).trans (congrArg d.scope (e.apply_symm_apply j))) b) := by
  funext k
  by_cases hk : k=j
  · subst k
    simp only [transportTuple,Function.update_self]
  · have hi : e.symm k≠e.symm j := fun h => hk (e.symm.injective h)
    simp only [transportTuple,Function.update_of_ne hi,Function.update_of_ne hk]

theorem EquivalentByArguments.noDummy (e : c.EquivalentByArguments d)
    (hno : Relations.NoDummy c.relation) : Relations.NoDummy d.relation := by
  intro j
  obtain ⟨a,ha,b,hb⟩ := hno (e.arguments.symm j)
  refine ⟨c.transportTuple d e.arguments e.scope_eq a,?_,
    castValue ((e.scope_eq (e.arguments.symm j)).trans
      (congrArg d.scope (e.arguments.apply_symm_apply j))) b,?_⟩
  · exact fun h => ha ((e.relation_iff a).mpr h)
  · have h := (e.relation_iff (Function.update a (e.arguments.symm j) b)).mp hb
    rwa [transportTuple_update_symm c d] at h

end ImpDichotomy.CSP.Heterogeneous.Constraint

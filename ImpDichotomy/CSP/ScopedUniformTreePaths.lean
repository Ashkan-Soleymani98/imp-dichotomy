import ImpDichotomy.CSP.ProjectedLiftPaths
import ImpDichotomy.CSP.ScopedProjectionPaths

/-! # Scoped and coded paths agree at every current-domain family

The constraints and argument positions are fixed before choosing domains.
Both path translations therefore preserve the actual endpoint relation
simultaneously for the original and reduced domains. This is stronger
than merely finding a path with the same original endpoint relation.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D] {P : ScopedInstance (Fin n) D}

@[simp] theorem TreePath.withDomains_self {x y : Fin n} (p : TreePath P x y) :
    p.withDomains P.domains=p := by
  induction p with
  | nil => rfl
  | cons c hc first last rest ih => exact congrArg (TreePath.cons c hc first last) ih

def TreePath.changeEndpoints {x y x' y' : Fin n} (p : TreePath P x y)
    (hx : x=x') (hy : y=y') : TreePath P x' y' := hx ▸ hy ▸ p

@[simp] theorem TreePath.supports_changeEndpoints {x y x' y' : Fin n}
    (p : TreePath P x y) (hx : x=x') (hy : y=y') (a b : D) :
    (p.changeEndpoints hx hy).Supports a b ↔ p.Supports a b := by
  subst x'; subst y'; rfl

@[simp] theorem TreePath.withDomains_changeEndpoints {x y x' y' : Fin n}
    (p : TreePath P x y) (hx : x=x') (hy : y=y') (domains : Domains (Fin n) D) :
    (p.changeEndpoints hx hy).withDomains domains =
      (p.withDomains domains).changeEndpoints hx hy := by
  subst x'; subst y'; rfl

theorem TreePath.exists_coded_uniform {x y : Fin n} (p : TreePath P x y)
    (hx : x∈P.vars) (hy : y∈P.vars) :
    ∃ q : CSP.ConstraintPath P.codedInstance ⟨x,hx⟩ ⟨y,hy⟩,
      ∀ domains : Domains (Fin n) D, ∀ a b,
        q.Supports (fun z : P.vars => domains z.val) a b ↔ (p.withDomains domains).Supports a b := by
  induction p with
  | nil x => exact ⟨.nil _,fun _ _ _ => Iff.rfl⟩
  | cons c hc first last rest ih =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
      obtain ⟨q,hq⟩ := ih (P.scopes_subset _ (List.get_mem _ i) last.property) hy
      refine ⟨.cons (P.codedScopeLink i first last) q,?_⟩
      intro domains a b
      change (∃ d,(P.codedScopeLink i first last).Supports (fun z : P.vars => domains z.val) a d ∧
        q.Supports (fun z : P.vars => domains z.val) d b) ↔
        ∃ d,(a,d)∈(P.constraints.get i).binaryProjection domains first last ∧
          (rest.withDomains domains).Supports d b
      apply exists_congr
      intro d
      exact and_congr ((P.withDomains domains).codedScopeLink_supports_iff i first last a d) (hq domains d b)

theorem exists_scopedConstraint_of_link_uniform {x y : P.vars}
    (link : CSP.ConstraintLink P.codedInstance x y) :
    ∃ c∈P.constraints,∃ u v : c.scope,u.val=x.val ∧ v.val=y.val ∧
      ∀ domains : Domains (Fin n) D,∀ a b,
        link.Supports (fun z : P.vars => domains z.val) a b ↔ (a,b)∈c.binaryProjection domains u v := by
  rcases link with ⟨constraint,member,first,last,hx,hy⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  let u := (Algorithm.finiteScopeIndex (P.constraints.get i).scope).symm first
  let v := (Algorithm.finiteScopeIndex (P.constraints.get i).scope).symm last
  refine ⟨P.constraints.get i,List.get_mem _ i,u,v,
    congrArg (fun q : P.vars => q.val) hx,congrArg (fun q : P.vars => q.val) hy,?_⟩
  intro domains a b
  simpa [ScopedInstance.withDomains,codedScopeLink,CSP.ConstraintLink.Supports,u,v] using
    (P.withDomains domains).codedScopeLink_supports_iff i u v a b

theorem exists_treePath_of_coded_uniform {x y : P.vars}
    (path : CSP.ConstraintPath P.codedInstance x y) :
    ∃ p : TreePath P x.val y.val,∀ domains : Domains (Fin n) D,∀ a b,
      path.Supports (fun z : P.vars => domains z.val) a b ↔ (p.withDomains domains).Supports a b := by
  induction path with
  | nil x => exact ⟨.nil x.val,fun _ _ _ => Iff.rfl⟩
  | @cons x y z link rest ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨c,hc,u,v,hux,hvy,hlink⟩ := exists_scopedConstraint_of_link_uniform link
      let p' := p.changeEndpoints hvy.symm rfl
      let result := (TreePath.cons c hc u v p').changeEndpoints hux rfl
      refine ⟨result,?_⟩
      intro domains a b
      simp only [result,TreePath.withDomains_changeEndpoints,TreePath.supports_changeEndpoints]
      change (∃ d,link.Supports (fun q : P.vars => domains q.val) a d ∧
        rest.Supports (fun q : P.vars => domains q.val) d b) ↔
        ∃ d,(a,d)∈c.binaryProjection domains u v ∧ (p'.withDomains domains).Supports d b
      apply exists_congr
      intro d
      apply and_congr (hlink domains a d)
      simpa only [p',TreePath.withDomains_changeEndpoints,TreePath.supports_changeEndpoints] using hp domains d b

theorem IsLinked.exists_full_treePath [Fintype D] (hlinked : P.IsLinked)
    (hcycle : P.IsCycleConsistent) (x : P.vars) (hx : P.Occurs x.val) :
    ∃ p : TreePath P x.val x.val,∀ a∈P.domains x.val,∀ b∈P.domains x.val,
      p.Supports a b := by
  obtain ⟨path,hpath⟩ := CSP.exists_path_defining_linked hcycle x
  obtain ⟨p,hp⟩ := exists_treePath_of_coded_uniform path
  refine ⟨p,?_⟩
  intro a ha b hb
  have hlinked' : CSP.LinkedByPaths P.codedInstance P.codedDomains x a b :=
    (P.coded_valueConnected_iff x x a b ha).mp (hlinked x.val hx a ha b hb)
  have h := (hp P.domains a b).mp ((hpath a b).mp hlinked')
  simpa only [TreePath.withDomains_self] using h

end ImpDichotomy.CSP.ScopedInstance

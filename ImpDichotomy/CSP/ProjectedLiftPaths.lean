import ImpDichotomy.CSP.ProjectedDomainLifts
import ImpDichotomy.CSP.ScopedTreePaths

/-! # Exact path lifting before and after actual table projection

A path in the original-domain projected lift is lifted to the chosen
original constraints. Its original support relation is identical. Using
the same original path with reduced domains gives exactly a path in the
reduced projected instance. Every omitted coordinate is witnessed in the
original table and obeys the corresponding current domain.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

theorem ScopedConstraint.project_binaryProjection_iff
    (c : ScopedConstraint X D) (domains : Domains X D) (S : Finset X)
    (first last : (c.project domains S).scope) (a b : D) :
    (a,b) ∈ (c.project domains S).binaryProjection domains first last ↔
      (a,b) ∈ c.binaryProjection domains
        ⟨first.val,(Finset.mem_inter.mp first.property).1⟩
        ⟨last.val,(Finset.mem_inter.mp last.property).1⟩ := by
  constructor
  · intro h
    obtain ⟨t,ht,_,hfirst,hlast⟩ := (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mp h
    obtain ⟨row,hrow,hadm,heq⟩ := (c.mem_project_table domains S t).mp ht
    exact (c.mem_binaryProjection domains _ _ a b).mpr
      ⟨row,hrow,hadm,(heq first).trans hfirst,(heq last).trans hlast⟩
  · intro h
    obtain ⟨row,hrow,hadm,hfirst,hlast⟩ := (c.mem_binaryProjection domains _ _ a b).mp h
    let t : (c.project domains S).scope → D :=
      fun x => row ⟨x.val,(Finset.mem_inter.mp x.property).1⟩
    have ht : t ∈ (c.project domains S).table :=
      (c.mem_project_table domains S t).mpr ⟨row,hrow,hadm,fun _ => rfl⟩
    exact (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mpr
      ⟨t,ht,c.project_table_admissible domains S ht,hfirst,hlast⟩

namespace ScopedInstance

def TreePath.withDomains {P : ScopedInstance X D} {x y : X}
    (path : TreePath P x y) (domains : Domains X D) : TreePath (P.withDomains domains) x y :=
  match path with
  | .nil x => .nil (P := P.withDomains domains) x
  | .cons c hc first last rest =>
      .cons (P := P.withDomains domains) c hc first last (rest.withDomains domains)

namespace DomainProjectionSources

variable {P Q : ScopedInstance X D} {B : Domains X D}

set_option maxHeartbeats 1000000 in
theorem originalLift_path (S : DomainProjectionSources P Q B)
    (hdom : ∀ x ∈ Q.vars,Q.domains x = B x) {x y : X}
    (path : TreePath S.originalLift x y) (hx : x ∈ Q.vars) (hy : y ∈ Q.vars) :
    ∃ original : TreePath P x y, ∃ reduced : TreePath Q x y,
      (∀ a b, original.Supports a b ↔ path.Supports a b) ∧
      (∀ a b, (original.withDomains B).Supports a b ↔ reduced.Supports a b) := by
  induction path with
  | nil x =>
      refine ⟨.nil x,.nil x,fun _ _ => Iff.rfl,?_⟩
      intro a b
      change (a=b ∧ a∈B x) ↔ (a=b ∧ a∈Q.domains x)
      rw [hdom x hx]
  | @cons c hc first last z rest ih =>
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      let raw := P.constraints.get (S.source j)
      let cp := raw.project B (S.keep j)
      have hcp : cp ∈ Q.constraints := by rw [show cp=Q.constraints.get j from S.projected j]; exact List.get_mem _ j
      have hlast : last.val ∈ Q.vars := Q.scopes_subset cp hcp last.property
      obtain ⟨original,reduced,hA,hB⟩ := ih hlast hy
      let firstRaw : raw.scope := ⟨first.val,(Finset.mem_inter.mp first.property).1⟩
      let lastRaw : raw.scope := ⟨last.val,(Finset.mem_inter.mp last.property).1⟩
      refine ⟨.cons raw (List.get_mem _ (S.source j)) firstRaw lastRaw original,
        .cons cp hcp first last reduced,?_,?_⟩
      · intro a b
        change (∃ d,(a,d)∈raw.binaryProjection P.domains firstRaw lastRaw ∧ original.Supports d b) ↔
          (∃ d,(a,d)∈(S.originalTable j).binaryProjection P.domains first last ∧ rest.Supports d b)
        exact exists_congr (fun d => and_congr
          (raw.project_binaryProjection_iff P.domains (S.keep j) first last a d).symm (hA d b))
      · intro a b
        change (∃ d,(a,d)∈raw.binaryProjection B firstRaw lastRaw ∧ (original.withDomains B).Supports d b) ↔
          (∃ d,(a,d)∈cp.binaryProjection Q.domains first last ∧ reduced.Supports d b)
        apply exists_congr
        intro d
        apply and_congr _ (hB d b)
        let firstB : (raw.project B (S.keep j)).scope := ⟨first.val,first.property⟩
        let lastB : (raw.project B (S.keep j)).scope := ⟨last.val,last.property⟩
        have hproj := raw.project_binaryProjection_iff B (S.keep j) firstB lastB a d
        rw [← hproj]
        constructor
        · intro hedge
          obtain ⟨row,hrow,hadm,hfirst,hlast⟩ := (cp.mem_binaryProjection B first last a d).mp hedge
          apply (cp.mem_binaryProjection Q.domains first last a d).mpr
          refine ⟨row,hrow,?_,hfirst,hlast⟩
          intro v
          rw [hdom v.val (Q.scopes_subset cp hcp v.property)]
          exact hadm v
        · intro hedge
          obtain ⟨row,hrow,hadm,hfirst,hlast⟩ := (cp.mem_binaryProjection Q.domains first last a d).mp hedge
          apply (cp.mem_binaryProjection B first last a d).mpr
          refine ⟨row,hrow,?_,hfirst,hlast⟩
          intro v
          rw [← hdom v.val (Q.scopes_subset cp hcp v.property)]
          exact hadm v

end DomainProjectionSources
end ScopedInstance
end ImpDichotomy.CSP

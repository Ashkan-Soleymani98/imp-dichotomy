import ImpDichotomy.CSP.ScopedCoding
import ImpDichotomy.CSP.FinitePartitionPropagation
import ImpDichotomy.CSP.ConstraintPathRelations

/-! # Actual path-link witnesses for every enumerated partition edge -/

namespace ImpDichotomy.CSP

open Algorithm

variable {n : ℕ} {D : Type} [DecidableEq D]

namespace ScopedInstance

def codedScopeLink (P : ScopedInstance (Fin n) D) (i : Fin P.constraints.length)
    (x y : (P.constraints.get i).scope) :
    ConstraintLink P.codedInstance
      ⟨x.val, P.scopes_subset _ (List.get_mem _ i) x.property⟩
      ⟨y.val, P.scopes_subset _ (List.get_mem _ i) y.property⟩ where
  constraint := P.codedConstraint i
  member := List.mem_ofFn.mpr ⟨i, rfl⟩
  first := finiteScopeIndex (P.constraints.get i).scope x
  last := finiteScopeIndex (P.constraints.get i).scope y
  first_scope := by apply Subtype.ext; simp [codedConstraint]
  last_scope := by apply Subtype.ext; simp [codedConstraint]

theorem codedScopeLink_supports_iff (P : ScopedInstance (Fin n) D) (i : Fin P.constraints.length)
    (x y : (P.constraints.get i).scope) (a b : D) :
    (P.codedScopeLink i x y).Supports P.codedDomains a b ↔
      (a, b) ∈ (P.constraints.get i).binaryProjection P.domains x y := by
  constructor
  · rintro ⟨u, hu, hadm, hfirst, hlast⟩
    apply (ScopedConstraint.mem_binaryProjection _ P.domains x y a b).mpr
    refine ⟨fun q => u (finiteScopeIndex (P.constraints.get i).scope q),
      (P.mem_codedLanguage_table i u).mp hu, ?_, hfirst, hlast⟩
    intro q
    have h := hadm.1 (finiteScopeIndex (P.constraints.get i).scope q)
    simpa [codedScopeLink, codedConstraint, codedDomains] using h
  · intro h
    obtain ⟨u, hu, hadm, hfirst, hlast⟩ :=
      (ScopedConstraint.mem_binaryProjection _ P.domains x y a b).mp h
    refine ⟨fun q => u ((finiteScopeIndex (P.constraints.get i).scope).symm q),
      Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_, ?_, ?_⟩
    · constructor
      · intro q
        exact hadm _
      · intro q r hqr
        have hval := congrArg (fun v : P.vars => v.val) hqr
        exact congrArg u (Subtype.ext hval)
    · simpa [codedScopeLink] using hfirst
    · simpa [codedScopeLink] using hlast

theorem exists_codedScopeLink (P : ScopedInstance (Fin n) D)
    (c : ScopedConstraint (Fin n) D) (hc : c ∈ P.constraints) (x y : c.scope) :
    ∃ link : ConstraintLink P.codedInstance
      ⟨x.val, P.scopes_subset c hc x.property⟩ ⟨y.val, P.scopes_subset c hc y.property⟩,
      ∀ a b, link.Supports P.codedDomains a b ↔ (a, b) ∈ c.binaryProjection P.domains x y := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  exact ⟨P.codedScopeLink i x y, P.codedScopeLink_supports_iff i x y⟩

end ScopedInstance

def PartitionEdge.RealizedBy (P : ScopedInstance (Fin n) D) (e : PartitionEdge P.domains) : Prop :=
  ∃ hs : e.source ∈ P.vars, ∃ ht : e.target ∈ P.vars,
    ∃ link : ConstraintLink P.codedInstance ⟨e.source, hs⟩ ⟨e.target, ht⟩,
      ∀ a b, link.Supports P.codedDomains a b ↔ (a, b) ∈ e.relation

theorem constraintPartitionEdge_realized (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (c : ScopedConstraint (Fin n) D) (hc : c ∈ P.constraints) (x y : c.scope) :
    (constraintPartitionEdge P hP c hc x y).RealizedBy P := by
  obtain ⟨link, hlink⟩ := P.exists_codedScopeLink c hc x y
  exact ⟨P.scopes_subset c hc x.property, P.scopes_subset c hc y.property, link, hlink⟩

theorem actualPartitionEdges_realized (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    ∀ e ∈ actualPartitionEdges P hP, e.RealizedBy P := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact constraintPartitionEdge_realized P hP c.val c.property x y

end ImpDichotomy.CSP

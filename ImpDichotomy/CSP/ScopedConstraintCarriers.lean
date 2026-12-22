import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.ConstraintTupleExtensions

/-! # Any physical scoped clause on declared typed variable carriers -/

namespace ImpDichotomy.CSP.ScopedConstraint

open Algebra Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]

def onCarriers (c : ScopedConstraint X D) (vars : Finset X) (hscope : c.scope⊆vars)
    (domains : Domains X D) : Heterogeneous.Constraint vars (fun x => (domains x.val : Set D)) where
  Index := c.scope
  enumeration := inferInstance
  scope x := ⟨x.val,hscope x.property⟩
  relation := {a | (fun x => (a x).val)∈c.table}

instance onCarriers_indexDecidableEq (c : ScopedConstraint X D) (vars : Finset X)
    (hscope : c.scope⊆vars) (domains : Domains X D) :
    DecidableEq (c.onCarriers vars hscope domains).Index := inferInstanceAs (DecidableEq c.scope)

theorem onCarriers_congr (vars : Finset X) (domains : Domains X D)
    (c d : ScopedConstraint X D) (heq : c=d) (hc : c.scope⊆vars) (hd : d.scope⊆vars) :
    c.onCarriers vars hc domains=d.onCarriers vars hd domains := by
  cases heq
  rfl

theorem onCarriers_scope_injective (c : ScopedConstraint X D) (vars : Finset X)
    (hscope : c.scope⊆vars) (domains : Domains X D) :
    Function.Injective (c.onCarriers vars hscope domains).scope := by
  intro a b h
  exact Subtype.ext (congrArg (fun x : vars => x.val) h)

theorem onCarriers_compatible {r : ℕ} (w : (Fin r→D)→D)
    (c : ScopedConstraint X D) (vars : Finset X) (hscope : c.scope⊆vars)
    (A : ScopedInstance.ClosedDomains (X := X) w)
    (hclosed : IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D))) :
    (c.onCarriers vars hscope A.domains).Compatible (fun x => A.operation x.val) := by
  intro rows hrows
  exact hclosed (fun i x => (rows i x).val) hrows

theorem onCarriers_scopeVariables (c : ScopedConstraint X D) (vars : Finset X)
    (hscope : c.scope⊆vars) (domains : Domains X D) (x : vars) :
    x∈(c.onCarriers vars hscope domains).scopeVariables ↔ x.val∈c.scope := by
  constructor
  · rintro ⟨i,hi⟩
    exact (congrArg Subtype.val hi) ▸ i.property
  · intro hx
    exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩

end ImpDichotomy.CSP.ScopedConstraint

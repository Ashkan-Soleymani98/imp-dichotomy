import ImpDichotomy.CSP.CrucialCriticality

/-!
# Actual copied constraints in unsatisfiable expanded coverings

The semantic occurrence from cruciality has exactly the original scope:
omitting a genuine coordinate contradicts predicate equivalence.  Finite
argument orderings are then matched by an actual equivalence, and every
raw relation tuple is transported exactly.  This is source 8.24 up to an
explicit change of argument indices, with no copied-constraint premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {m l k : ℕ}

theorem castValue_assignment {x y : X} (h : x = y) (a : ∀ x, A x) :
    castValue h (a x) = a y := by cases h; rfl

namespace Constraint

theorem exists_argument_equiv_of_scopeVariables_eq (c d : Constraint X A)
    (hinjc : Function.Injective c.scope) (hinjd : Function.Injective d.scope)
    (hscope : c.scopeVariables = d.scopeVariables) :
    ∃ e : c.Index ≃ d.Index, ∀ i, c.scope i = d.scope (e i) := by
  classical
  have hm : ∀ i : c.Index, ∃ j : d.Index, d.scope j = c.scope i := by
    intro i
    exact (Eq.to_iff (congrArg (fun S => c.scope i ∈ S) hscope)).mp ⟨i, rfl⟩
  choose f hf using hm
  have hinj : Function.Injective f := by
    intro i j hij
    exact hinjc ((hf i).symm.trans ((congrArg d.scope hij).trans (hf j)))
  have hsurj : Function.Surjective f := by
    intro j
    have hj : d.scope j ∈ d.scopeVariables := ⟨j, rfl⟩
    have hic : d.scope j ∈ c.scopeVariables :=
      (Eq.to_iff (congrArg (fun S : Set X => d.scope j ∈ S) hscope)).mpr hj
    obtain ⟨i, hi⟩ := hic
    exact ⟨i, hinjd ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => (hf i).symm⟩

/-- The actual dependent tuple transport along a verified argument
bijection.  All casts use the displayed equality of original variables. -/
def transportTuple (c d : Constraint X A) (e : c.Index ≃ d.Index)
    (hscope : ∀ i, c.scope i = d.scope (e i)) (t : ∀ i, A (c.scope i)) :
    ∀ j, A (d.scope j) := fun j =>
  castValue ((hscope (e.symm j)).trans (congrArg d.scope (e.apply_symm_apply j))) (t (e.symm j))

theorem transportTuple_assignment (c d : Constraint X A) (e : c.Index ≃ d.Index)
    (hscope : ∀ i, c.scope i = d.scope (e i)) (a : ∀ x, A x) :
    c.transportTuple d e hscope (fun i => a (c.scope i)) = fun j => a (d.scope j) := by
  funext j
  exact castValue_assignment _ a

/-- Exact equality of both actual relation tables after the actual
argument reindexing, including the nullary case. -/
structure EquivalentByArguments (c d : Constraint X A) where
  arguments : c.Index ≃ d.Index
  scope_eq : ∀ i, c.scope i = d.scope (arguments i)
  relation_iff : ∀ t : ∀ i, A (c.scope i),
    t ∈ c.relation ↔ c.transportTuple d arguments scope_eq t ∈ d.relation

theorem exists_equivalentByArguments [∀ x, Nonempty (A x)]
    (c d : Constraint X A) [DecidableEq c.Index]
    (hinjc : Function.Injective c.scope) (hinjd : Function.Injective d.scope)
    (hno : Relations.NoDummy c.relation) (hweak : d.WeakerOrEquivalent c)
    (heq : d.SemanticallyEquivalent c) : Nonempty (c.EquivalentByArguments d) := by
  have hscope := c.scopeVariables_eq_of_weaker_equivalent_noDummy d hinjc hno hweak heq
  obtain ⟨e, he⟩ := c.exists_argument_equiv_of_scopeVariables_eq d hinjc hinjd hscope
  refine ⟨⟨e, he, ?_⟩⟩
  intro t
  obtain ⟨a, ha⟩ := c.exists_assignment_realizing hinjc t
  have hlocal : (fun i => a (c.scope i)) = t := funext ha
  have htransport : c.transportTuple d e he t = fun j => a (d.scope j) := by
    rw [← hlocal]
    exact c.transportTuple_assignment d e he a
  rw [htransport, ← hlocal]
  exact (Eq.to_iff (congrArg (fun S => a ∈ S) heq)).symm

end Constraint

/-- Source 8.24 as an actual constraint-table occurrence, with an explicit
argument equivalence allowing different finite index names/orderings. -/
theorem System.IsCrucialConstraint.exists_copied_parent_constraint
    [∀ x, Nonempty (A x)] {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected)
    (hinj : Function.Injective (P.constraint selected).scope)
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    (hcover : ExpandedCovering P parent Q)
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (parent y)))
    (hunsat : Q.restrictedSolutions (fun y => D (parent y)) = ∅) :
    ∃ j : Fin l, Nonempty ((P.constraint selected).EquivalentByArguments
      ((Q.constraint j).pushForward parent)) := by
  obtain ⟨j, hQinj, hweak, heq⟩ := hcr.exists_equivalent_parent_constraint hcover hcompatible hunsat
  exact ⟨j, (P.constraint selected).exists_equivalentByArguments
    ((Q.constraint j).pushForward parent) hinj hQinj hcr.no_dummy hweak heq⟩

end ImpDichotomy.CSP.Heterogeneous

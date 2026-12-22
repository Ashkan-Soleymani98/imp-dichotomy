import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# Binary constraints between two actual copies of one parent variable

Both physical names and their parent equalities are explicit.  The table
casts both values to their common carrier; compatibility and the
reflexive expanded-cover branch are proved for the actual constraint.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X V : Type} {A : X → Type} {k : ℕ}

def parentPairConstraint (parent : V → X) (x : X) (u v : V)
    (hu : parent u = x) (hv : parent v = x) (R : Set (A x × A x)) :
    Constraint V (fun z => A (parent z)) where
  Index := Fin 2
  enumeration := inferInstance
  scope := ![u, v]
  relation := {t | (castValue hu (t 0), castValue hv (t 1)) ∈ R}

theorem parentPairConstraint_satisfies_iff (parent : V → X) (x : X) (u v : V)
    (hu : parent u = x) (hv : parent v = x) (R : Set (A x × A x))
    (a : ∀ z, A (parent z)) :
    (parentPairConstraint parent x u v hu hv R).Satisfies a ↔
      (castValue hu (a u), castValue hv (a v)) ∈ R := Iff.rfl

theorem parentPairConstraint_compatible (parent : V → X) (x : X) (u v : V)
    (hu : parent u = x) (hv : parent v = x) {R : Set (A x × A x)}
    (w : ∀ x, (Fin k → A x) → A x) (hR : CompatibleRelation (w x) (w x) R) :
    (parentPairConstraint parent x u v hu hv R).Compatible (fun z => w (parent z)) := by
  intro rows hrows
  change (castValue hu (w (parent u) (fun q => rows q (0 : Fin 2))),
    castValue hv (w (parent v) (fun q => rows q (1 : Fin 2)))) ∈ R
  rw [castValue_operation w hu, castValue_operation w hv]
  exact hR _ _ hrows

theorem parentPairConstraint_reflexive_branch (parent : V → X) (x : X) (u v : V)
    (hu : parent u = x) (hv : parent v = x) {R : Set (A x × A x)}
    (href : ∀ a : A x, (a, a) ∈ R) :
    (∀ i i' : (parentPairConstraint parent x u v hu hv R).Index,
      parent ((parentPairConstraint parent x u v hu hv R).scope i) =
        parent ((parentPairConstraint parent x u v hu hv R).scope i')) ∧
      ∀ a : ∀ x, A x, ((parentPairConstraint parent x u v hu hv R).pushForward parent).Satisfies a := by
  constructor
  · intro i i'
    change Fin 2 at i i'
    fin_cases i <;> fin_cases i'
    · rfl
    · exact hu.trans hv.symm
    · exact hv.trans hu.symm
    · rfl
  · intro a
    change (castValue hu (a (parent u)), castValue hv (a (parent v))) ∈ R
    rw [castValue_assignment hu a, castValue_assignment hv a]
    exact href (a x)

end ImpDichotomy.CSP.Heterogeneous

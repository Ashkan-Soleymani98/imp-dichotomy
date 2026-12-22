import ImpDichotomy.CSP.CrucialInstances
import ImpDichotomy.CSP.ConstraintTupleExtensions
import ImpDichotomy.CSP.ParallelogramExtension

/-! # Actual corner witnesses supplied by all weaker constraints

A compatible relation failing a displayed parallelogram partition has a
strictly larger compatible three-corner extension. Hence every assignment
satisfying the literal conjunction of all weaker constraints has actual
three-corner witnesses at that partition, as used in source 9.8.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X : Type} {A : X → Type} [∀ x, Nonempty (A x)] {r : ℕ}

theorem allWeaker_three_corners (c : Constraint X A)
    (w : ∀ x, (Fin r → A x) → A x) (hinj : Function.Injective c.scope)
    (hclosed : c.Compatible w) (a : ∀ x, A x) (ha : a∈c.allWeaker w)
    (free : Set c.Index) [DecidablePred (fun i => i∈free)]
    (hnot : ¬ParallelogramAt c.relation free) :
    ∃ b : ∀ i, A (c.scope i),
      splice free (fun i => a (c.scope i)) b∈c.relation ∧
      splice free b (fun i => a (c.scope i))∈c.relation ∧ b∈c.relation := by
  have hstrict := parallelogramExtension_strict_of_failure hnot
  have hcompatible : (c.withRelation (parallelogramExtension c.relation free)).Compatible w :=
    parallelogramExtension_closed _ hclosed free
  exact ha _ hcompatible (c.withRelation_weakerThan_of_strict hinj hstrict)

end ImpDichotomy.CSP.Heterogeneous.Constraint

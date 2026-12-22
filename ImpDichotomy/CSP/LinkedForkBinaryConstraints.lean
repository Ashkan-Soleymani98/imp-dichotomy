import ImpDichotomy.CSP.BinaryCriticalArity
import ImpDichotomy.CSP.CoordinateLinkedPaths

/-!
# Actual linked-fork equality forces binary critical constraints

The two binary projection witnesses give a literal two-step native path.
If linked pairs equal the coordinate fork, the proved third-coordinate
fork growth is impossible.  This derives the binary constraint case in
the first branch of Zhuk 9.13 from the actual path semantics.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}
  [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

omit [∀ j, DecidableEq (P.constraint j).Index] in
theorem Constraint.binaryProjectionFork_subset_linked (j : Fin m)
    (hinj : Function.Injective (P.constraint j).scope) (i i' : (P.constraint j).Index) :
    binaryLeftFork (binaryProjection (P.constraint j).relation i i') ⊆
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) := by
  rintro ⟨a, b⟩ ⟨z, ⟨t, ht, hti, hti'⟩, ⟨u, hu, hui, hui'⟩⟩
  refine ⟨(ConstraintPath.step j i i').append (.step j i' i), z, ?_, ?_⟩
  · exact ⟨t, ht, (P.constraint j).coherentTuple_of_scope_injective hinj t, hti, hti'⟩
  · exact ⟨u, hu, (P.constraint j).coherentTuple_of_scope_injective hinj u, hui', hui⟩

include F in
theorem ForkData.binary_arguments_of_linked_eq [∀ x, Finite (A x)]
    (j : Fin m) (hinj : Function.Injective (P.constraint j).scope) (i : (P.constraint j).Index)
    (hlinked : P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) =
      coordinateFork (P.constraint j).relation i) :
    ∃ i' : (P.constraint j).Index, i ≠ i' ∧ ∀ q, q = i ∨ q = i' := by
  apply (F.critical j).exists_binary_endpoints_of_projectedFork_le
    (F.subdirect j) i (F.rectangular j i)
  intro i' _
  rw [← hlinked]
  exact Constraint.binaryProjectionFork_subset_linked j hinj i i'

end ImpDichotomy.CSP.Heterogeneous

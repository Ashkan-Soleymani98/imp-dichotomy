import ImpDichotomy.CSP.CertifiedBinaryOpenWitnesses

/-!
# Every actual next-stage assignment lies in the selected stable extension

Leastness of the literal selected cover gives every strict compatible
weakening at the specified assignment. In particular it gives the
coordinate extension by the actual least stable congruence cover. This
statement retains the original assignment and requires no binary arity.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem after_assignment_allWeaker (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope)
    (a : ∀ y, A (parent F root y))
    (ha : a ∈ (prefixSystem F root hk hcycle (r.val+1)).Solutions) :
    a ∈ (selectedConstraint F root hk hcycle r).allWeaker (fun y => w (parent F root y)) := by
  change a ∈ ((system F root hk hcycle (prefixTables F root r.val)).constraint
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r)).allWeaker _
  rw [constraint_copiedPosition]
  have hscopeCopy : Function.Injective (copiedConstraint F root (prefixTables F root r.val) r).scope := by
    intro x y hxy
    apply hinj ((F.componentList root).get r)
    have h := congrArg (parent F root) hxy
    exact (parent_rename F root 0 _).symm.trans (h.trans (parent_rename F root 0 _))
  apply (copiedConstraint F root (prefixTables F root r.val) r).satisfies_allWeaker_of_least_cover
    (fun y => w (parent F root y)) hscopeCopy (copied_selected_cover_least F root r) a
  have h := ha (copiedPosition F root hk hcycle (prefixTables F root (r.val+1)) r)
  unfold prefixSystem at h
  rwa [constraint_copiedPosition] at h

theorem after_assignment_coordinateExtension (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope)
    (a : ∀ y, A (parent F root y))
    (ha : a ∈ (prefixSystem F root hk hcycle (r.val+1)).Solutions) :
    (fun q => a ((selectedConstraint F root hk hcycle r).scope q)) ∈
      coordinateExtension (selectedConstraint F root hk hcycle r).relation i
        (chosenStableCover (selectedFork_irreducible F root hk hcycle r i)) := by
  classical
  letI (y : Variable F root) : Nonempty (A (parent F root y)) := ⟨a y⟩
  let hc := selectedFork_irreducible F root hk hcycle r i
  have hclosed := coordinateExtension_closed (fun q => w (parent F root
      ((selectedConstraint F root hk hcycle r).scope q)))
    (selectedConstraint_critical F root hk hcycle r).meet_irreducible.closed i (chosenStableCover_compatible hc)
  have hstrict : (selectedConstraint F root hk hcycle r).relation ⊂
      coordinateExtension (selectedConstraint F root hk hcycle r).relation i (chosenStableCover hc) := by
    apply coordinateExtension_strict (selectedConstraint_subdirect F root hk hcycle r)
    exact chosenStableCover_strict hc
  exact after_assignment_allWeaker F root hk hcycle r hinj a ha
    ((selectedConstraint F root hk hcycle r).withRelation
      (coordinateExtension (selectedConstraint F root hk hcycle r).relation i (chosenStableCover hc))) hclosed
    ((selectedConstraint F root hk hcycle r).withRelation_weakerThan_of_strict
      (selectedConstraint_scope_injective F root hk hcycle r hinj) hstrict)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

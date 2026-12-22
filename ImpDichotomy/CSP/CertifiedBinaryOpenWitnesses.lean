import ImpDichotomy.CSP.OpenGadgetLinkRows

/-!
# Binary open witnesses retaining the actual after-cover assignment

The starting assignment is an actual solution at the next finite scan
stage. Leastness of the literal selected cover makes it satisfy every
strict compatible weakening. The binary repair keeps every existing
value and adds only the three fresh values, so its old read is still
that exact next-stage solution. This stronger certificate is needed for
the covered-component path in source 2322--25; arbitrary open solutions
are not asserted to satisfy the selected cover.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

set_option maxHeartbeats 800000 in
theorem binary_exists_certified_open_witness (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i j : (selectedConstraint F root hk hcycle r).Index) (hij : i ≠ j)
    (hbinary : ∀ q, q=i ∨ q=j)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D)
    (hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    ∃ g : ∀ z, A (gadgetParent F root hk hcycle r i z),
      g ∈ (selectedOpenBridgeGadget F root hk hcycle r i).restrictedSolutions
        (fun z => D (gadgetParent F root hk hcycle r i z)) ∧
      BridgeInsertion.oldRead (prefixSystem F root hk hcycle r.val)
        (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i g ∈
          (prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions (fun y => D (parent F root y)) := by
  classical
  obtain ⟨a, ha, haD⟩ := hafter
  letI (y : Variable F root) : Nonempty (A (parent F root y)) := ⟨a y⟩
  have hscope := selectedConstraint_scope_injective F root hk hcycle r hinj
  have haWeak : a ∈ (selectedConstraint F root hk hcycle r).allWeaker (fun y => w (parent F root y)) := by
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
  obtain ⟨S,hS,hstrict,hleast⟩ :=
    (selectedConstraint_critical F root hk hcycle r).meet_irreducible.exists_cover
  have haS : (fun q => a ((selectedConstraint F root hk hcycle r).scope q)) ∈ S :=
    haWeak ((selectedConstraint F root hk hcycle r).withRelation S) hS
      ((selectedConstraint F root hk hcycle r).withRelation_weakerThan_of_strict hscope hstrict)
  obtain ⟨b,_,hg⟩ := BridgeInsertion.binary_open_restricted_solution_of_least_cover
    (w := fun y => w (parent F root y)) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    hscope (selectedConstraint_critical F root hk hcycle r).meet_irreducible.closed
    (selectedConstraint_subdirect F root hk hcycle r) rfl
    (selectedFork_irreducible F root hk hcycle r i) (selectedOptimalBridge_optimal F root hk hcycle r i)
    j hij hbinary (fun y => D (parent F root y))
    (prefixSystem_oneConsistent F root hk hcycle r.val hinj D hone) hleast a haD
    (before_other_satisfied_of_after F root hk hcycle r a ha) haS
  exact ⟨BridgeInsertion.extend (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i a b
    (a ((selectedConstraint F root hk hcycle r).scope i)) b, hg, ha, haD⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

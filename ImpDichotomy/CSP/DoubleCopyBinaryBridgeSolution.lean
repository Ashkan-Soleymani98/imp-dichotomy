import ImpDichotomy.CSP.DoubleCopyBridgeGadget
import ImpDichotomy.CSP.DoubleCopyDomainSupport
import ImpDichotomy.CSP.CrucialBinaryBridgeSolution

/-!
# The reduced deletion step at an actual binary selected copy

The finite scan supplies cruciality.  Original one-consistency supplies
one-consistency of the literal assembled stage.  All fork, bridge, table
cover, and reduced fresh-value premises are derived, leaving only the
explicit binary arity and the source's original domain support.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def selectedOpenBridgeGadget (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :=
  BridgeInsertion.openSystem (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge F root hk hcycle r i)

set_option maxHeartbeats 800000 in
theorem binary_selectedOpenBridgeGadget_satisfiable (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i j : (selectedConstraint F root hk hcycle r).Index) (hij : i ≠ j)
    (hbinary : ∀ q, q = i ∨ q = j)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => D (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun z => D (parent F root z))).Nonempty) :
    ((selectedOpenBridgeGadget F root hk hcycle r i).restrictedSolutions
      (fun z => D (parent F root
        (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
          (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z)))).Nonempty := by
  exact BridgeInsertion.crucial_binary_open_restricted_solution
    (w := fun z => w (parent F root z)) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedConstraint_scope_injective F root hk hcycle r hinj)
    (selectedConstraint_critical F root hk hcycle r).meet_irreducible
    (selectedConstraint_subdirect F root hk hcycle r) rfl
    (selectedFork_irreducible F root hk hcycle r i) (selectedOptimalBridge_optimal F root hk hcycle r i)
    j hij hbinary (fun z => D (parent F root z))
    (prefixSystem_oneConsistent F root hk hcycle r.val hinj D hone)
    (first_replacement_crucial F root hk hcycle D hinj r hbefore hafter)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

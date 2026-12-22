import ImpDichotomy.CSP.DoubleCopyBinaryBridgeSolution
import ImpDichotomy.CSP.LinearFiberRepair
import ImpDichotomy.CSP.LinearKernelRepair

/-!
# Actual higher-arity repair obstruction and its linear-quotient branch

Every input refers to the original instance or to the literal first
crossing.  Selected-table criticality, subdirectness, rectangularity,
fork irreducibility, the normalized bridge, and cruciality are derived.
An unresolved general case is retained as a concrete disjoint fiber.
If the actual coordinate quotient is linear and the selected smaller
domain is nonlinear, the obstruction is eliminated in arbitrary arity.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

set_option maxHeartbeats 800000 in
theorem selected_repair_obstruction_of_open_empty (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) (D : ∀ x, Set (A x))
    (hw : IsIdempotent (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => D (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun z => D (parent F root z))).Nonempty)
    (hempty : (selectedOpenBridgeGadget F root hk hcycle r i).restrictedSolutions
      (fun z => D (parent F root
        (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
          (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z))) = ∅) :
    Nonempty (BridgeInsertion.ReducedRepairObstruction (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (fun z => w (parent F root z)) (selectedFork F root hk hcycle r i)
      (fun z => D (parent F root z)) (chosenStableCover (selectedFork_irreducible F root hk hcycle r i))) := by
  exact BridgeInsertion.crucial_repair_obstruction_of_open_empty
    (w := fun z => w (parent F root z)) (c := selectedFork F root hk hcycle r i)
    (B := selectedOptimalBridge F root hk hcycle r i)
    (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedConstraint_scope_injective F root hk hcycle r hinj)
    (selectedConstraint_critical F root hk hcycle r).meet_irreducible
    (selectedConstraint_subdirect F root hk hcycle r) (selectedConstraint_rectangular F root hk hcycle r i)
    rfl hw (selectedFork_irreducible F root hk hcycle r i)
    (selectedOptimalBridge_optimal F root hk hcycle r i) (fun z => D (parent F root z))
    (first_replacement_crucial F root hk hcycle D hinj r hbefore hafter) hempty

set_option maxHeartbeats 800000 in
theorem selectedOpenBridgeGadget_satisfiable_of_linear_quotient_nonlinear_domain
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) (D : ∀ x, Set (A x))
    (hw : IsSpecialWeakNearUnanimity (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (harity : 2 ≤ k) (hlinear : IsLinear (selectedFork F root hk hcycle r i).quotientOperation)
    (hD : BinaryAbsorbs (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))) Set.univ
        (D (parent F root ((selectedConstraint F root hk hcycle r).scope i))) ∨
      IsCenter (w (parent F root ((selectedConstraint F root hk hcycle r).scope i)))
        (D (parent F root ((selectedConstraint F root hk hcycle r).scope i))) ∨
      IsPCSubuniverse (w (parent F root ((selectedConstraint F root hk hcycle r).scope i)))
        (D (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => D (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun z => D (parent F root z))).Nonempty) :
    ((selectedOpenBridgeGadget F root hk hcycle r i).restrictedSolutions
      (fun z => D (parent F root
        (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
          (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z)))).Nonempty := by
  exact BridgeInsertion.crucial_open_satisfiable_of_linear_quotient_nonlinear_domain
    (w := fun z => w (parent F root z)) (c := selectedFork F root hk hcycle r i)
    (D := fun z => D (parent F root z)) (B := selectedOptimalBridge F root hk hcycle r i)
    (P := prefixSystem F root hk hcycle r.val)
    (selected := copiedPosition F root hk hcycle (prefixTables F root r.val) r) (i := i)
    (selectedConstraint_scope_injective F root hk hcycle r hinj)
    (selectedConstraint_critical F root hk hcycle r).meet_irreducible
    (selectedConstraint_subdirect F root hk hcycle r) (selectedConstraint_rectangular F root hk hcycle r i)
    rfl hw harity (selectedFork_irreducible F root hk hcycle r i)
    (selectedOptimalBridge_optimal F root hk hcycle r i) hlinear hD
    (first_replacement_crucial F root hk hcycle D hinj r hbefore hafter)

set_option maxHeartbeats 800000 in
theorem selectedOpenBridgeGadget_satisfiable_of_linear_domain_lt_kernel
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) (D : ∀ x, Set (A x))
    (hw : IsIdempotent (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hlt : selectedFork F root hk hcycle r i <
      linearKernel (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hD : IsLinearSubuniverse (w (parent F root ((selectedConstraint F root hk hcycle r).scope i)))
      (D (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => D (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun z => D (parent F root z))).Nonempty) :
    ((selectedOpenBridgeGadget F root hk hcycle r i).restrictedSolutions
      (fun z => D (parent F root
        (BridgeInsertion.parent (prefixSystem F root hk hcycle r.val)
          (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i z)))).Nonempty := by
  exact BridgeInsertion.crucial_open_satisfiable_of_linear_domain_lt_kernel
    (w := fun z => w (parent F root z)) (c := selectedFork F root hk hcycle r i)
    (D := fun z => D (parent F root z)) (B := selectedOptimalBridge F root hk hcycle r i)
    (P := prefixSystem F root hk hcycle r.val)
    (selected := copiedPosition F root hk hcycle (prefixTables F root r.val) r) (i := i)
    (selectedConstraint_scope_injective F root hk hcycle r hinj)
    (selectedConstraint_critical F root hk hcycle r).meet_irreducible
    (selectedConstraint_subdirect F root hk hcycle r) (selectedConstraint_rectangular F root hk hcycle r i)
    rfl hw (selectedFork_irreducible F root hk hcycle r i)
    (selectedOptimalBridge_optimal F root hk hcycle r i) hlt hD
    (first_replacement_crucial F root hk hcycle D hinj r hbefore hafter)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

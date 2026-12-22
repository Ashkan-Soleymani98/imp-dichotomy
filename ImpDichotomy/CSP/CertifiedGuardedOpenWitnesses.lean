import ImpDichotomy.CSP.AfterCoverCoordinateExtensions
import ImpDichotomy.CSP.FixedAssignmentRepairs

/-!
# Certified open witnesses in the two proved general-arity repair regimes

The exact next-stage assignment is retained as the old read of the
constructed open solution. The algebraic guards are unchanged: either
the fork quotient is linear and the new domain is nonlinear, or the fork
lies strictly below the linear kernel and the new domain is linear.
Neither guard is inferred from optimality or irreducibility alone.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

structure CertifiedOpenWitness (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (D : ∀ x, Set (A x)) where
  assignment : ∀ z, A (gadgetParent F root hk hcycle r i z)
  open_solution : assignment ∈ (selectedOpenBridgeGadget F root hk hcycle r i).restrictedSolutions
    (fun z => D (gadgetParent F root hk hcycle r i z))
  after_solution : BridgeInsertion.oldRead (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i assignment ∈
      (prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions (fun y => D (parent F root y))

theorem binary_nonempty_certifiedOpenWitness (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i j : (selectedConstraint F root hk hcycle r).Index) (hij : i ≠ j)
    (hbinary : ∀ q, q=i ∨ q=j)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D)
    (hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root hk hcycle r i D) := by
  obtain ⟨g,hg,ha⟩ := binary_exists_certified_open_witness F root hk hcycle r i j hij hbinary hinj D hone hafter
  exact ⟨⟨g,hg,ha⟩⟩

theorem certifiedOpenWitness_of_repair (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) (D : ∀ x, Set (A x))
    (a : ∀ y, A (parent F root y))
    (ha : a ∈ (prefixSystem F root hk hcycle (r.val+1)).Solutions)
    (haD : ∀ y, a y ∈ D (parent F root y))
    (hrepair : ∃ b ∈ D (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      b ∈ coordinateFiber (selectedConstraint F root hk hcycle r).relation
        (fun q => a ((selectedConstraint F root hk hcycle r).scope q)) i ∧
      (a ((selectedConstraint F root hk hcycle r).scope i),b) ∈
        chosenStableCover (selectedFork_irreducible F root hk hcycle r i)) :
    Nonempty (CertifiedOpenWitness F root hk hcycle r i D) := by
  obtain ⟨b,hbD,hbR,hpair⟩ := hrepair
  refine ⟨{
    assignment := BridgeInsertion.extend (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i a b
      (a ((selectedConstraint F root hk hcycle r).scope i)) b
    open_solution := ?_
    after_solution := ⟨ha,haD⟩
  }⟩
  exact BridgeInsertion.open_restricted_solution_of_repair
    (w := fun y => w (parent F root y)) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedConstraint_scope_injective F root hk hcycle r hinj)
    (selectedFork_irreducible F root hk hcycle r i) (selectedOptimalBridge_optimal F root hk hcycle r i)
    (fun y => D (parent F root y)) a haD
    (before_other_satisfied_of_after F root hk hcycle r a ha) b hbD hbR hpair

set_option maxHeartbeats 800000 in
theorem exists_certified_open_of_linear_quotient_nonlinear_domain
    (root : Fin m) (hk : 2 ≤ k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) (D : ∀ x, Set (A x))
    (hw : IsSpecialWeakNearUnanimity (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))))
    (hlinear : IsLinear (selectedFork F root (by omega) hcycle r i).quotientOperation)
    (hD : BinaryAbsorbs (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))) Set.univ
        (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))) ∨
      IsCenter (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)))
        (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))) ∨
      IsPCSubuniverse (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)))
        (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))))
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i D) := by
  obtain ⟨a,ha,haD⟩ := hafter
  apply certifiedOpenWitness_of_repair F root (by omega) hcycle r i hinj D a ha haD
  exact fixed_reduced_repair_of_linear_quotient_nonlinear_domain
    (w := fun q => w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope q)))
    (c := selectedFork F root (by omega) hcycle r i)
    (fun q => a ((selectedConstraint F root (by omega) hcycle r).scope q)) _ (haD _)
    (selectedConstraint_rectangular F root (by omega) hcycle r i) rfl hw hk
    (selectedFork_irreducible F root (by omega) hcycle r i) hlinear hD
    (after_assignment_coordinateExtension F root (by omega) hcycle r i hinj a ha)

set_option maxHeartbeats 800000 in
theorem exists_certified_open_of_linear_domain_lt_kernel
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ q, Function.Injective (P.constraint q).scope) (D : ∀ x, Set (A x))
    (hlt : selectedFork F root hk hcycle r i <
      linearKernel (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hD : IsLinearSubuniverse (w (parent F root ((selectedConstraint F root hk hcycle r).scope i)))
      (D (parent F root ((selectedConstraint F root hk hcycle r).scope i))))
    (hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root hk hcycle r i D) := by
  obtain ⟨a,ha,haD⟩ := hafter
  apply certifiedOpenWitness_of_repair F root hk hcycle r i hinj D a ha haD
  exact fixed_reduced_repair_of_linear_domain_lt_kernel
    (w := fun q => w (parent F root ((selectedConstraint F root hk hcycle r).scope q)))
    (c := selectedFork F root hk hcycle r i)
    (fun q => a ((selectedConstraint F root hk hcycle r).scope q)) _ (haD _)
    (selectedFork_irreducible F root hk hcycle r i) hlt hD
    (after_assignment_coordinateExtension F root hk hcycle r i hinj a ha)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

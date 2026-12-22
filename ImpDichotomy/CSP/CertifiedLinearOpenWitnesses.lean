import ImpDichotomy.CSP.LinearCoverCoordinateChoice
import ImpDichotomy.CSP.CertifiedGuardedOpenWitnesses
import ImpDichotomy.CSP.CertifiedNonlinearOpenWitnesses
import ImpDichotomy.CSP.DoubleCopyDomainSupport
import ImpDichotomy.CSP.StructuralFamilyPullbacks
import ImpDichotomy.CSP.NativeScopedSystems

/-!
# Actual minimal-linear cover crossings admit a certified open witness

One-consistency supplies an actual original reduced row. The failing
after-cover tuple forces some coordinate fork quotient to be nonlinear.
That selected coordinate admits the proved linear-domain repair. The
exact after assignment is retained. No linearity or kernel-comparison
guard is supplied by the caller.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

set_option maxHeartbeats 1200000 in
theorem first_linear_cover_has_nonlinear_fork
    (hmin : IsMinimalReductionOfType P.toScoped .linear A B)
    (hw : IsWeakNearUnanimity v) (hk : 2 ≤ k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (j : (selectedConstraint F root (by omega) hcycle r).Index)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (a : ∀ y,(A.domains (parent F root y) : Set D))
    (ha : a∈(prefixSystem F root (by omega) hcycle (r.val+1)).Solutions)
    (haD : ∀ y,a y∈A.relative B (parent F root y)) :
    ∃ i : (selectedConstraint F root (by omega) hcycle r).Index,
      ¬IsLinear (selectedFork F root (by omega) hcycle r i).quotientOperation := by
  classical
  have hsupport := prefixSystem_oneConsistent F root (by omega) hcycle r.val hinj
    (A.relative B) hone
  obtain ⟨row,hrow,_,hrowD,_⟩ := hsupport
    (copiedPosition F root (by omega) hcycle (prefixTables F root r.val) r)
    j (a ((selectedConstraint F root (by omega) hcycle r).scope j)) (haD _)
  have hnot := (after_assignment_selected_key_of_before_empty F root (by omega) hcycle
    r (A.relative B) hbefore a ha haD).1
  obtain ⟨i,hi⟩ := exists_nonlinear_fork_quotient_of_reduced_failure
    (fun q => A.operation (parent F root ((selectedConstraint F root (by omega) hcycle r).scope q)))
    (fun q => restrictedOperation_idempotent (A.closed _) hw.1) hk
    (selectedConstraint_critical F root (by omega) hcycle r).meet_irreducible.closed
    (selectedConstraint_subdirect F root (by omega) hcycle r)
    (selectedConstraint_rectangular F root (by omega) hcycle r)
    (fun q => A.relative B (parent F root ((selectedConstraint F root (by omega) hcycle r).scope q)))
    (fun q => hmin.2 _ (Finset.mem_univ _)) hrow hrowD (fun q => haD _) hnot
  exact ⟨i,by simpa only [selectedFork] using hi⟩

set_option maxHeartbeats 1200000 in
theorem exists_some_certified_open_of_minimal_linear
    (hmin : IsMinimalReductionOfType P.toScoped .linear A B)
    (hw : IsWeakNearUnanimity v) (hk : 2 ≤ k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hone : P.IsOneConsistentOn (A.relative B))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty) :
    ∃ i : (selectedConstraint F root (by omega) hcycle r).Index,
      Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i (A.relative B)) := by
  classical
  obtain ⟨j,_⟩ := first_replacement_has_min_argument F root (by omega) hcycle
    (A.relative B) r hbefore hafter
  have hindex : Nonempty (selectedConstraint F root (by omega) hcycle r).Index := by
    rw [selectedConstraint_eq]
    exact ⟨j⟩
  obtain ⟨j⟩ := hindex
  obtain ⟨a,ha,haD⟩ := hafter
  obtain ⟨i,hi⟩ := first_linear_cover_has_nonlinear_fork F hmin hw hk root hcycle r j
    hinj hone hbefore a ha haD
  refine ⟨i,?_⟩
  apply certifiedOpenWitness_of_repair F root (by omega) hcycle r i hinj (A.relative B) a ha haD
  let x := parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)
  have hno : NoProperBinaryAbsorber (A.operation x) := (hmin.1.2 x (Finset.mem_univ _)).1
  have hD : IsLinearSubuniverse (A.operation x) (A.relative B x) :=
    (hmin.1.2 x (Finset.mem_univ _)).2.2
  exact fixed_reduced_repair_of_nonlinear_quotient_linear_domain
    (R := (selectedConstraint F root (by omega) hcycle r).relation) (i := i)
    (w := fun q => A.operation (parent F root ((selectedConstraint F root (by omega) hcycle r).scope q)))
    (c := selectedFork F root (by omega) hcycle r i)
    (fun q => a ((selectedConstraint F root (by omega) hcycle r).scope q)) (A.relative B x)
    (haD ((selectedConstraint F root (by omega) hcycle r).scope i)) hk hno
    (selectedConstraint_rectangular F root (by omega) hcycle r i) rfl
    (selectedFork_irreducible F root (by omega) hcycle r i) hi hD
    (after_assignment_coordinateExtension F root (by omega) hcycle r i hinj a ha)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

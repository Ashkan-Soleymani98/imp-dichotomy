import ImpDichotomy.Complexity.MachineMaintainedEquationBatch
import ImpDichotomy.Complexity.MaintainedEquationRank

/-!
# Genuine mixed-prime rank descent for a proper learned equation batch

A nonlinked quotient image can have arbitrary codimension. The argument
uses only the literal appended matrices: homogeneous kernels decrease,
and removing an old affine point while retaining feasibility makes one
prime kernel strictly smaller. No single-hyperplane assumption is used.
-/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open FiniteFieldPinMachine CSP.FiniteFieldColumnElimination

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem kernel_append_batch_le (rows batch : List (Equation F n)) : kernel (rows++batch)≤kernel rows := by
  intro v hv
  rw [mem_kernel] at hv ⊢
  exact fun r hr=>hv r (List.mem_append_left _ hr)

theorem kernel_append_batch_lt_of_removed_point (rows batch : List (Equation F n))
    (hsat : Satisfiable (rows++batch)) (v : Fin n→F)
    (hold : v∈solutionSet rows) (hremoved : v∉solutionSet (rows++batch)) :
    kernel (rows++batch)<kernel rows := by
  apply lt_of_le_of_ne (kernel_append_batch_le rows batch)
  intro heq
  obtain ⟨point,hpoint⟩ := hsat
  have hpold : point∈solutionSet rows := fun r hr=>hpoint r (List.mem_append_left _ hr)
  have hdiff := (solution_iff_sub_kernel rows point hpold v).mp hold
  rw [←heq] at hdiff
  exact hremoved ((solution_iff_sub_kernel (rows++batch) point hpoint v).mpr hdiff)

theorem rank_append_batch_lt_of_removed_point (rows batch : List (Equation F n))
    (hsat : Satisfiable (rows++batch)) (v : Fin n→F)
    (hold : v∈solutionSet rows) (hremoved : v∉solutionSet (rows++batch)) :
    Module.finrank F (kernel (rows++batch))<Module.finrank F (kernel rows) :=
  Submodule.finrank_lt_finrank_of_lt (kernel_append_batch_lt_of_removed_point rows batch hsat v hold hremoved)

end ImpDichotomy.Complexity.FiniteFieldBasisMachine

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary
open CSP.FiniteFieldColumnElimination

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance rankBatchPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem primeRank_append_batch_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (batch : Rows) (q : primePalette w hm) :
    primeRank w hm (MaintainedEquationBatchMachine.append (input,batch)) q≤primeRank w hm input q := by
  unfold primeRank
  rw [fieldRows_append_batch]
  exact Submodule.finrank_mono (FiniteFieldBasisMachine.kernel_append_batch_le _ _)

theorem rank_append_batch_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (batch : Rows) :
    rank w hm (MaintainedEquationBatchMachine.append (input,batch))≤rank w hm input :=
  Finset.sum_le_sum (fun q _=>primeRank_append_batch_le w hm input batch q)

theorem rank_append_batch_lt_of_removed_point (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (batch : Rows) (hgnew : allGaussian w hm (MaintainedEquationBatchMachine.append (input,batch))=true)
    (v : LinearSolutionImage.Space w hm input.2)
    (hold : ∀q : primePalette w hm,v q∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q))
    (hremoved : ¬∀q : primePalette w hm,v q∈FiniteFieldPinMachine.solutionSet
      (fieldRows w hm (MaintainedEquationBatchMachine.append (input,batch)) q)) :
    rank w hm (MaintainedEquationBatchMachine.append (input,batch))<rank w hm input := by
  classical
  obtain ⟨q,hq⟩ := not_forall.mp hremoved
  have hsat := ((allGaussian_correct w hm (MaintainedEquationBatchMachine.append (input,batch))).mp hgnew) q
  have hdrop : primeRank w hm (MaintainedEquationBatchMachine.append (input,batch)) q<primeRank w hm input q := by
    unfold primeRank
    rw [fieldRows_append_batch] at hsat hq ⊢
    exact FiniteFieldBasisMachine.rank_append_batch_lt_of_removed_point _ _ hsat (v q) (hold q) hq
  apply Finset.sum_lt_sum
  · exact fun r _=>primeRank_append_batch_le w hm input batch r
  · exact ⟨q,Finset.mem_univ _,hdrop⟩

theorem rank_append_batch_lt_of_removed_target (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (batch : Rows) (hgold : allGaussian w hm input=true)
    (hgnew : allGaussian w hm (MaintainedEquationBatchMachine.append (input,batch))=true)
    (v : LinearSolutionImage.Space w hm input.2)
    (hold : v∈MaintainedLinearChartMachine.affineTarget w hm input.2 (charts w hm input))
    (hremoved : v∉MaintainedLinearChartMachine.affineTarget w hm input.2
      (charts w hm (MaintainedEquationBatchMachine.append (input,batch)))) :
    rank w hm (MaintainedEquationBatchMachine.append (input,batch))<rank w hm input := by
  apply rank_append_batch_lt_of_removed_point w hm input batch hgnew v ((mem_affineTarget_iff w hm input hgold v).mp hold)
  intro hnew
  exact hremoved ((mem_affineTarget_iff w hm (MaintainedEquationBatchMachine.append (input,batch)) hgnew v).mpr hnew)

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

namespace ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

local instance failedBatchPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem batch_run_failure_implies_unsatisfiable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (rows batch : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hbatch : ∀v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw,∀q : primePalette w hm,
      ∀e∈batch,e.1=q.val → FiniteFieldColumnElimination.Holds
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw) e) (v q))
    (hfailure : (MaintainedEquationBatchMachine.run w hm ((rows,raw),batch)).2.1=false) :
    ¬P.Solutions.Nonempty :=
  infeasible_implies_unsatisfiable w hm P hclosed hne raw hraw (rows++batch)
    (append_batch_retains w hm P hclosed hne raw hraw rows batch hrows hbatch) hfailure

end ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

import ImpDichotomy.Complexity.MachineMaintainedMixedStep

/-!
# Global strict kernel-rank descent of an actually selected sparse cut

The measure sums the actual current prime-matrix kernel dimensions. A
selected tagged row changes exactly its prime block. Its dense coefficients
are recovered from distinct original column names, and actual regenerated
Gaussian feasibility supplies the satisfiability premise for strict descent.
This progress theorem does not assert preservation of original CSP solutions.
-/

namespace ImpDichotomy.Complexity.MaintainedMixedStepMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary IndexedPrimeEquationMachine
open CSP.FiniteFieldColumnElimination

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem selected_step_other_primes (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (hselected : (run w hm solve input).2.1=true) :
    ∃q : primePalette w hm,(cut w hm solve input).2.1=q.val ∧
      ∀r : primePalette w hm,r≠q →
        MaintainedEquationChartMachine.fieldRows w hm ((next w hm solve input).1,input.1.2) r=
          MaintainedEquationChartMachine.fieldRows w hm input.1 r := by
  obtain ⟨q,hnonzero,hdual,heq⟩ := MaintainedMixedCutMachine.selected_nonzero_sparse w hm solve (context w hm input) hselected
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  have he : (cut w hm solve input).2.1=q.val := by
    rw [show (cut w hm solve input).2=
      (MaintainedPrimeCutMachine.sparse q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve (context w hm input)).2 from heq]
    rfl
  refine ⟨q,he,?_⟩
  intro r hrq
  rw [next_of_selected w hm solve input hselected]
  exact MaintainedEquationChartMachine.fieldRows_append_other w hm input.1 _ q r he hrq

theorem selected_step_rank_drop (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (hcolumns : ∀q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val input.1.2).Nodup)
    (hold : (run w hm solve input).1=true) (hselected : (run w hm solve input).2.1=true)
    (hnew : (run w hm solve input).2.2.2.1=true) :
    MaintainedEquationChartMachine.rank w hm (next w hm solve input) < MaintainedEquationChartMachine.rank w hm input.1 := by
  let ctx := context w hm input
  have hcutflag : (MaintainedMixedCutMachine.run w hm solve ctx).1=true := hselected
  obtain ⟨q,hnonzero,hdual,heq⟩ := MaintainedMixedCutMachine.selected_nonzero_sparse w hm solve ctx hcutflag
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  let alphabet := FiniteFieldPinMachine.alphabet (F := ZMod q.val)
  have hc := MaintainedPrimeCutMachine.hasNonzero_needsCut q.val w hm alphabet solve ctx hnonzero
  have holdParts : LinearEquationTemplateMachine.feasible input.1.2=true ∧
      MaintainedEquationChartMachine.allGaussian w hm input.1=true := by
    simpa only [run,MaintainedEquationChartMachine.run,Bool.and_eq_true] using hold
  have hnewParts : LinearEquationTemplateMachine.feasible (next w hm solve input).2=true ∧
      MaintainedEquationChartMachine.allGaussian w hm (next w hm solve input)=true := by
    simpa only [run,MaintainedEquationChartMachine.run,Bool.and_eq_true] using hnew
  have hgq := (MaintainedEquationChartMachine.allGaussian_eq_true_iff w hm input.1).mp holdParts.2 q
  obtain ⟨k,point,basis,hchart,hpoint,hlin,hspan,hcount⟩ :=
    MaintainedEquationChartMachine.charts_canonical w hm input.1 q hgq
  have hctxchart : MaintainedPrimeLearningMachine.selectedChart q.val ctx=MaintainedPrimeLearningMachine.canonicalChart q.val point basis := hchart
  let equation := MaintainedPrimeLearningMachine.sourceEquation q.val w hm alphabet solve ctx k
  have htarget : equation.target=1 :=
    MaintainedPrimeLearningMachine.sourceEquation_target_one q.val w hm alphabet solve ctx point basis hctxchart hc
  let columns := ActiveLinearCoordinateMachine.columns w hm q.val input.1.2
  obtain ⟨a,ha,hflag,htag,hdense⟩ := AffineSparseEquationMachine.write_dense_spec q.val columns (hcolumns q)
    point basis hlin (fun _=>0) equation.anchor equation.coefficients 1
  have hsparse : MaintainedPrimeCutMachine.sparse q.val w hm alphabet solve ctx=
      AffineSparseEquationMachine.write q.val (columns,AffineEquationTransportMachine.canonicalInput point basis (fun _=>0)
        equation.anchor equation.coefficients 1) := by
    rw [MaintainedPrimeCutMachine.sparse,MaintainedPrimeLearningMachine.transportInput_canonical q.val w hm alphabet solve ctx point basis hctxchart,htarget]
    rfl
  let e := (cut w hm solve input).2
  have heq' : e=(MaintainedPrimeCutMachine.sparse q.val w hm alphabet solve ctx).2 := heq
  have he : e.1=q.val := by rw [heq',hsparse]; exact htag
  have hrow : PrimeSparseMatrixMachine.vectorEquation q.val columns e=
      AffineEquationTransport.transportedRow point a equation.anchor equation.coefficients 1 := by
    rw [heq',hsparse]
    exact hdense
  have hnext : next w hm solve input=MaintainedEquationChartMachine.append input.1 e := next_of_selected w hm solve input hselected
  have hsat : Satisfiable (MaintainedEquationChartMachine.fieldRows w hm (MaintainedEquationChartMachine.append input.1 e) q) := by
    have hg := (MaintainedEquationChartMachine.allGaussian_eq_true_iff w hm (next w hm solve input)).mp hnewParts.2 q
    have hs := (MaintainedEquationChartMachine.gaussian_correct w hm (next w hm solve input) q).mp hg
    rw [hnext] at hs
    exact hs
  have hrows := MaintainedEquationChartMachine.fieldRows_append_same w hm input.1 e q he
  rw [hrow] at hrows
  rw [hrows] at hsat
  have hdrop : MaintainedEquationChartMachine.primeRank w hm (MaintainedEquationChartMachine.append input.1 e) q <
      MaintainedEquationChartMachine.primeRank w hm input.1 q := by
    unfold MaintainedEquationChartMachine.primeRank
    rw [hrows]
    exact AffineEquationTransport.rank_drop_of_satisfiable_one
      (MaintainedEquationChartMachine.fieldRows w hm input.1 q) point a hpoint basis hspan equation.anchor equation.coefficients ha hsat
  rw [hnext]
  exact MaintainedEquationChartMachine.rank_drop_of_prime_drop w hm input.1 e q he hdrop

end ImpDichotomy.Complexity.MaintainedMixedStepMachine

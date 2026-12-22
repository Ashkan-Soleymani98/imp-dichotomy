import ImpDichotomy.Complexity.MachineMaintainedEquationCharts
import ImpDichotomy.Complexity.MaintainedPrimeRefreshCorrectness

/-! # Exact all-store Gaussian semantics and matrix-derived chart invariants -/

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary IndexedPrimeEquationMachine
open CSP.FiniteFieldColumnElimination

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance storePrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

noncomputable def fieldRows (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) :
    List (CSP.FiniteFieldColumnElimination.Equation (ZMod q.val) (ActiveLinearCoordinateMachine.columns w hm q.val input.2).length) :=
  (PrimeSparseMatrixMachine.equations q.val (data w hm q.val input)).map
    (PrimeSparseMatrixMachine.vectorEquation q.val (ActiveLinearCoordinateMachine.columns w hm q.val input.2))

theorem gaussian_correct (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) :
    gaussian w hm q input=true ↔ Satisfiable (fieldRows w hm input q) :=
  PrimeSparseMatrixMachine.solve_eq_true_iff_matrix q.val (data w hm q.val input)

theorem allGaussian_eq_true_iff (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :
    allGaussian w hm input=true ↔ ∀q : primePalette w hm,gaussian w hm q input=true := by
  rw [allGaussian,EncodedFiniteConjunctionMachine.run_eq_true_iff]
  simp only [gaussianFunctions,List.forall_mem_map,Finset.mem_toList,Finset.mem_attach,true_implies]

theorem allGaussian_correct (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :
    allGaussian w hm input=true ↔ ∀q : primePalette w hm,Satisfiable (fieldRows w hm input q) := by
  rw [allGaussian_eq_true_iff]
  exact forall_congr' fun q=>gaussian_correct w hm input q

theorem block_prime (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) :
    (block w hm q input).1=q.val := rfl

theorem charts_eq (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :
    charts w hm input=(primePalette w hm).attach.toList.map
      (fun q=>(q.val,((block w hm q input).2.1.2,(block w hm q input).2.2.map Prod.snd))) := by
  simp only [charts,blocks,blockFunctions,EncodedFiniteFamilyMachine.run,MaintainedLinearChartMachine.fromBlocks,
    List.map_map,Function.comp_def,MaintainedLinearChartMachine.fromBlock,block_prime]

theorem lookup_charts (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) :
    MaintainedLinearChartMachine.lookup (charts w hm input,q.val)=
      ((block w hm q input).2.1.2,(block w hm q input).2.2.map Prod.snd) := by
  rw [charts_eq]
  apply MaintainedLinearChartMachine.lookup_of_mem _
    (q.val,((block w hm q input).2.1.2,(block w hm q input).2.2.map Prod.snd))
  · exact List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩
  · intro a ha heq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have h : r=q := Subtype.ext heq
    subst r
    rfl

theorem lookup_charts_current (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) :
    MaintainedLinearChartMachine.lookup (charts w hm input,q.val)=MaintainedPrimeRefreshMachine.currentChart q.val
      (List.replicate (ActiveLinearCoordinateMachine.columns w hm q.val input.2).length (),
        (fieldRows w hm input q).map FiniteFieldRowMachine.canonical) := by
  rw [lookup_charts]
  simp only [block,PrimeAffineOutputMachine.output,PrimeAffineOutputMachine.encodeOutput,PrimeAffineOutputMachine.fieldOutput_canonical,
    MaintainedPrimeRefreshMachine.currentChart,CurrentPrimeLearningStepMachine.current,MaintainedPrimeRefreshMachine.encodeAffine,
    MaintainedPrimeRefreshMachine.encodeWord,MaintainedPrimeRefreshMachine.encodeDirection,fieldRows,List.map_map,Function.comp_def]
  rfl

theorem charts_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm)
    (hg : gaussian w hm q input=true) :
    ∃(k : ℕ) (point : Fin (ActiveLinearCoordinateMachine.columns w hm q.val input.2).length→ZMod q.val)
      (basis : Fin k→Fin (ActiveLinearCoordinateMachine.columns w hm q.val input.2).length→ZMod q.val),
      MaintainedLinearChartMachine.lookup (charts w hm input,q.val)=MaintainedPrimeLearningMachine.canonicalChart q.val point basis ∧
      point∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q) ∧ LinearIndependent (ZMod q.val) basis ∧
      Submodule.span (ZMod q.val) (Set.range basis)=FiniteFieldBasisMachine.kernel (fieldRows w hm input q) ∧
      k≤(ActiveLinearCoordinateMachine.columns w hm q.val input.2).length := by
  obtain ⟨indices,directions,hout,hn,hli,hspan,hcount,hflag,hpoint⟩ := FiniteFieldBasisMachine.output_affine_spec (fieldRows w hm input q)
  have hf := hflag.mpr ((gaussian_correct w hm input q).mp hg)
  obtain ⟨k,point,basis,hchart,hpoint',hlin,hspan',hcount'⟩ :=
    MaintainedPrimeRefreshMachine.currentChart_canonical q.val (fieldRows w hm input q) hf
  exact ⟨k,point,basis,(lookup_charts_current w hm input q).trans hchart,hpoint',hlin,hspan',hcount'⟩

theorem block_initial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    block w hm q (initial w hm R raw)=ActiveMixedLinearOutputMachine.block w hm R q raw := rfl

theorem gaussian_initial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    gaussian w hm q (initial w hm R raw)=ActiveMixedLinearOutputMachine.gaussianBlock w hm R q raw := rfl

theorem charts_initial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) (raw : ScopedInstanceMachine.Data (D := D)) :
    charts w hm (initial w hm R raw)=MaintainedLinearChartMachine.initialCharts w hm R raw := by
  simp only [charts,blocks,blockFunctions,EncodedFiniteFamilyMachine.run,MaintainedLinearChartMachine.initialCharts,
    ActiveMixedLinearOutputMachine.blocks,ActiveMixedLinearOutputMachine.blockFunctions,List.map_map,Function.comp_def,block_initial]

theorem allGaussian_initial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) (raw : ScopedInstanceMachine.Data (D := D)) :
    allGaussian w hm (initial w hm R raw)=ActiveMixedLinearOutputMachine.allGaussian w hm R raw := by
  apply Bool.eq_iff_iff.mpr
  rw [allGaussian_eq_true_iff,ActiveMixedLinearOutputMachine.allGaussian_eq_true_iff]
  simp only [gaussian_initial]

theorem run_initial (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) (raw : ScopedInstanceMachine.Data (D := D)) :
    run w hm (initial w hm R raw)=((ActiveMixedLinearOutputMachine.run w hm R raw).1,
      MaintainedLinearChartMachine.initialCharts w hm R raw) := by
  rw [run,allGaussian_initial,charts_initial]
  rfl

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

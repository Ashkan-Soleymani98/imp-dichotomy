import ImpDichotomy.Complexity.MachineMaintainedPrimeLearning
import ImpDichotomy.Complexity.AffineLearningRawCorrectness

/-! # Exact supplied-chart learning and genuine affine dimension descent -/

namespace ImpDichotomy.Complexity.MaintainedPrimeLearningMachine

open CSP.FiniteFieldColumnElimination FiniteFieldRowMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n k : ℕ}
variable (p : ℕ) [Fact p.Prime]

def canonicalChart (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p) : MaintainedLinearChartMachine.Chart :=
  (List.ofFn (fun i=>(point i).val),List.ofFn (fun j=>List.ofFn (fun i=>(basis j i).val)))

theorem affine_canonical (context : Context (D := D)) (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis) :
    affine p context=(List.ofFn point,List.ofFn (fun i=>(0,List.ofFn (basis i)))) := by
  simp only [affine,hchart,canonicalChart,decodeWord,decodeDirection,List.map_ofFn,Function.comp_def,ZMod.natCast_zmod_val]

theorem declarations_canonical (context : Context (D := D)) (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis) : declarations p context=List.replicate k () := by
  simp only [declarations,hchart,canonicalChart,List.map_const',List.length_ofFn]

noncomputable def sourceEquation (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) (k : ℕ) :
    CSP.AffineLearning.AnchoredEquation (ZMod p) k :=
  (CSP.AffineLearning.learnEquation alphabet
    (fun z : Fin k→ZMod p=>MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context))).1

theorem learned_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis) :
    learned p w hm alphabet solve context=AffineLearningMachine.encodeEquation (sourceEquation p w hm alphabet solve context k) := by
  rw [learned,declarations_canonical p context point basis hchart]
  exact AffineLearningMachine.fullEquation_replicate alphabet (MaintainedPrimeParameterMachine.test p w hm solve) context
    (fun z : Fin k→ZMod p=>MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)) (fun _=>rfl)

theorem learned_target_one (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (hcut : needsCut p w hm solve context=true) : (learned p w hm alphabet solve context).2.2=1 := by
  change (AffineLearningMachine.outside (MaintainedPrimeParameterMachine.test p w hm solve) (declarations p context,context)).1=true at hcut
  simp only [learned,AffineLearningMachine.fullEquation,hcut,if_true,AnchoredAffineLearningMachine.equation]

theorem sourceEquation_target_one (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis) (hcut : needsCut p w hm solve context=true) :
    (sourceEquation p w hm alphabet solve context k).target=1 := by
  have h := learned_target_one p w hm alphabet solve context hcut
  rw [learned_canonical p w hm alphabet solve context point basis hchart] at h
  exact h

theorem transportInput_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis) :
    transportInput p w hm alphabet solve context=AffineEquationTransportMachine.canonicalInput point basis (fun _=>0)
      (sourceEquation p w hm alphabet solve context k).anchor
      (sourceEquation p w hm alphabet solve context k).coefficients
      (sourceEquation p w hm alphabet solve context k).target := by
  rw [transportInput,affine_canonical p context point basis hchart,learned_canonical p w hm alphabet solve context point basis hchart]
  rfl

/-- The chart is required to be the actual current matrix parameterization.
No correctness of the supplied Boolean answers is needed for this strict
rank decrease; their preservation meaning is a separate source theorem. -/
theorem detected_cut_rank_drop (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (rows : List (Equation (ZMod p) n)) (point : Fin n→ZMod p)
    (hpoint : point∈FiniteFieldPinMachine.solutionSet rows) (basis : Fin k→Fin n→ZMod p)
    (hlin : LinearIndependent (ZMod p) basis)
    (hspan : Submodule.span (ZMod p) (Set.range basis)=FiniteFieldBasisMachine.kernel rows)
    (hchart : selectedChart p context=canonicalChart p point basis) (hcut : needsCut p w hm solve context=true) :
    let equation := sourceEquation p w hm alphabet solve context k
    ∃a : Fin n→ZMod p,
      let nextRows := rows++[AffineEquationTransport.transportedRow point a equation.anchor equation.coefficients 1]
      advance p w hm alphabet solve ((List.replicate n (),rows.map canonical),context)=
        (true,((List.replicate n (),nextRows.map canonical),
          FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical))) ∧
      (((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true) ↔ Satisfiable nextRows) ∧
      ((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true →
        Module.finrank (ZMod p) (FiniteFieldBasisMachine.kernel nextRows)<Module.finrank (ZMod p) (FiniteFieldBasisMachine.kernel rows)) := by
  dsimp only
  rw [advance,transportInput_canonical p w hm alphabet solve context point basis hchart,
    sourceEquation_target_one p w hm alphabet solve context point basis hchart hcut]
  exact AffineEquationStepMachine.successful_step_rank_drop rows point hpoint basis hlin hspan (fun _=>0)
    (sourceEquation p w hm alphabet solve context k).anchor (sourceEquation p w hm alphabet solve context k).coefficients

theorem learned_equation_correct (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (complete : ∀a,a∈alphabet) (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : selectedChart p context=canonicalChart p point basis) (c : Fin k→ZMod p) (b : ZMod p)
    (horacle : ∀z : Fin k→ZMod p,MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)=true ↔
      CSP.AffineLearning.linearValue c z=b) (z : Fin k→ZMod p) :
    (AnchoredAffineLearningMachine.decodeEquation k (learned p w hm alphabet solve context)).Holds z ↔
      CSP.AffineLearning.linearValue c z=b := by
  rw [learned,declarations_canonical p context point basis hchart]
  exact AffineLearningMachine.fullEquation_correct alphabet complete (MaintainedPrimeParameterMachine.test p w hm solve) context
    (fun z : Fin k→ZMod p=>MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)) (fun _=>rfl) c b horacle z

end ImpDichotomy.Complexity.MaintainedPrimeLearningMachine

import ImpDichotomy.Complexity.MachineMaintainedPrimeRefresh

/-! # Matrix-derived chart coherence and actual strict rank descent -/

namespace ImpDichotomy.Complexity.MaintainedPrimeRefreshMachine

open CSP.FiniteFieldColumnElimination FiniteFieldRowMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem currentChart_canonical (rows : List (Equation (ZMod p) n))
    (hflag : (FiniteFieldBasisMachine.output (List.replicate n (),rows.map canonical)).1.1=true) :
    ∃(k : ℕ) (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p),
      currentChart p (List.replicate n (),rows.map canonical)=MaintainedPrimeLearningMachine.canonicalChart p point basis ∧
      point∈FiniteFieldPinMachine.solutionSet rows ∧ LinearIndependent (ZMod p) basis ∧
      Submodule.span (ZMod p) (Set.range basis)=FiniteFieldBasisMachine.kernel rows ∧ k≤n := by
  obtain ⟨k,point,basis,labels,hcurrent,hpoint,hlin,hspan,hcount⟩ :=
    CurrentPrimeLearningStepMachine.current_canonical p rows hflag
  refine ⟨k,point,basis,?_,hpoint,hlin,hspan,hcount⟩
  rw [currentChart,hcurrent]
  simp only [encodeAffine,encodeWord,encodeDirection,List.map_ofFn,Function.comp_def,MaintainedPrimeLearningMachine.canonicalChart]

theorem refreshed_chart_canonical (rows : List (Equation (ZMod p) n)) (context : Context (D := D))
    (hflag : (FiniteFieldBasisMachine.output (List.replicate n (),rows.map canonical)).1.1=true) :
    ∃(k : ℕ) (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p),
      MaintainedPrimeLearningMachine.selectedChart p (refresh p ((List.replicate n (),rows.map canonical),context))=
        MaintainedPrimeLearningMachine.canonicalChart p point basis ∧
      point∈FiniteFieldPinMachine.solutionSet rows ∧ LinearIndependent (ZMod p) basis ∧
      Submodule.span (ZMod p) (Set.range basis)=FiniteFieldBasisMachine.kernel rows ∧ k≤n := by
  rw [selected_refresh]
  exact currentChart_canonical p rows hflag

/-- Actual current Gaussian success supplies the coherence guard. The new
Gaussian failure and successful strict rank descent are explicit alternatives. -/
theorem detected_refresh_rank_drop (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (rows : List (Equation (ZMod p) n)) (context : Context (D := D))
    (hflag : (FiniteFieldBasisMachine.output (List.replicate n (),rows.map canonical)).1.1=true)
    (hcut : (run p w hm alphabet solve ((List.replicate n (),rows.map canonical),context)).1=true) :
    ∃(k : ℕ) (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p) (a : Fin n→ZMod p),
      let currentContext := refresh p ((List.replicate n (),rows.map canonical),context)
      let equation := MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve currentContext k
      let nextRows := rows++[AffineEquationTransport.transportedRow point a equation.anchor equation.coefficients 1]
      run p w hm alphabet solve ((List.replicate n (),rows.map canonical),context)=
        (true,(true,((List.replicate n (),nextRows.map canonical),
          FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)))) ∧
      (((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true) ↔ Satisfiable nextRows) ∧
      ((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true →
        Module.finrank (ZMod p) (FiniteFieldBasisMachine.kernel nextRows)<Module.finrank (ZMod p) (FiniteFieldBasisMachine.kernel rows)) := by
  obtain ⟨k,point,basis,hchart,hpoint,hlin,hspan,hcount⟩ := refreshed_chart_canonical p rows context hflag
  have hc : MaintainedPrimeLearningMachine.needsCut p w hm solve
      (refresh p ((List.replicate n (),rows.map canonical),context))=true := hcut
  obtain ⟨a,hstep,hgauss,hrank⟩ := MaintainedPrimeLearningMachine.detected_cut_rank_drop p w hm alphabet solve
    (refresh p ((List.replicate n (),rows.map canonical),context)) rows point hpoint basis hlin hspan hchart hc
  refine ⟨k,point,basis,a,?_,hgauss,hrank⟩
  simp only [run,MaintainedPrimeLearningMachine.run,hc,hstep]

theorem refreshed_reference (input : State p×Context (D := D)) : (refresh p input).1.2=input.2.1.2 := rfl
theorem refreshed_query (input : State p×Context (D := D)) : (refresh p input).2=input.2.2 := rfl

end ImpDichotomy.Complexity.MaintainedPrimeRefreshMachine

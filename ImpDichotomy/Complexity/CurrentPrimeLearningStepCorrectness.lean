import ImpDichotomy.Complexity.MachineCurrentPrimeLearningStep
import ImpDichotomy.Complexity.CurrentAffineLearningCorrectness

/-! # Actual current-basis extraction and strict descent of an observed cut

Current affine data are derived from the actual Gaussian output, rather
than supplied as an invariant. A detected outside parameter produces target
one. If the appended system remains feasible, its actual kernel rank drops.
This termination fact does not assume a CSP correctness oracle.
-/

namespace ImpDichotomy.Complexity.CurrentPrimeLearningStepMachine

open Algebra FiniteFieldRowMachine CSP.FiniteFieldColumnElimination

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem current_canonical (rows : List (Equation (ZMod p) n))
    (hflag : (FiniteFieldBasisMachine.output (List.replicate n (),rows.map canonical)).1.1=true) :
    ∃ (k : ℕ) (point : Fin n → ZMod p) (basis : Fin k → Fin n → ZMod p) (labels : Fin k → ℕ),
      current p (List.replicate n (),rows.map canonical)=
        (List.ofFn point,List.ofFn (fun i => (labels i,List.ofFn (basis i)))) ∧
      point∈FiniteFieldPinMachine.solutionSet rows ∧ LinearIndependent (ZMod p) basis ∧
      Submodule.span (ZMod p) (Set.range basis)=FiniteFieldBasisMachine.kernel rows ∧ k≤n := by
  classical
  obtain ⟨indices,directions,hout,hn,hli,hspan,hcount,hfeas,hpoint⟩:=FiniteFieldBasisMachine.output_affine_spec rows
  obtain ⟨point,hpointWord,hsolutions⟩:=hpoint hflag
  let basis : Fin indices.length → Fin n → ZMod p:=fun i => directions (indices.get i)
  let labels : Fin indices.length → ℕ:=fun i => (indices.get i).val
  have hb : indices.map (fun j => (j.val,List.ofFn (directions j)))=
      List.ofFn (fun i : Fin indices.length => (labels i,List.ofFn (basis i))) := by
    have h:=congrArg (fun xs : List (Fin n) => xs.map (fun j => (j.val,List.ofFn (directions j)))) (List.ofFn_get indices)
    dsimp only at h
    rw [List.map_ofFn] at h
    exact h.symm
  refine ⟨indices.length,point,basis,labels,?_,?_,hli,hspan,hcount⟩
  · change ((FiniteFieldBasisMachine.output (List.replicate n (),rows.map canonical)).1.2,
      (FiniteFieldBasisMachine.output (List.replicate n (),rows.map canonical)).2)=_
    rw [congrArg Prod.snd hpointWord,hout,hb]
  · rw [hsolutions]
    simp only [Set.mem_setOf_eq,sub_self,Submodule.zero_mem]

theorem detected_cut_rank_drop (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (rows : List (Equation (ZMod p) n))
    (references : References (D := D))
    (hgaussian : oldGaussian p ((List.replicate n (),rows.map canonical),references)=true)
    (hcut : needsCut p w hm R solve ((List.replicate n (),rows.map canonical),references)=true) :
    ∃ (k : ℕ) (point : Fin n → ZMod p) (basis : Fin k → Fin n → ZMod p) (a : Fin n → ZMod p),
      let equation:=CurrentAffineLearningMachine.sourceEquation alphabet
        (LinearTemplateFibreMachine.test p w hm R solve) point basis references
      let nextRows:=rows++[AffineEquationTransport.transportedRow point a equation.anchor equation.coefficients 1]
      advance p w hm R alphabet solve ((List.replicate n (),rows.map canonical),references)=
        (true,((List.replicate n (),nextRows.map canonical),
          FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical))) ∧
      (((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true) ↔ Satisfiable nextRows) ∧
      ((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true →
        Module.finrank (ZMod p) (FiniteFieldBasisMachine.kernel nextRows)<Module.finrank (ZMod p) (FiniteFieldBasisMachine.kernel rows)) := by
  obtain ⟨k,point,basis,labels,hcurrent,hpoint,hlin,hspan,hcount⟩:=current_canonical p rows hgaussian
  have hcontext : context p ((List.replicate n (),rows.map canonical),references)=
      CurrentAffineLearningMachine.canonicalContext point basis labels references := by
    rw [context,hcurrent]
    rfl
  have hcut' : CurrentAffineLearningMachine.needsCut (LinearTemplateFibreMachine.test p w hm R solve)
      (CurrentAffineLearningMachine.canonicalContext point basis labels references)=true := by
    simpa only [needsCut,hcontext] using hcut
  obtain ⟨a,hstep,hflag,hrank⟩:=CurrentAffineLearningMachine.canonical_cut_rank_drop alphabet
    (LinearTemplateFibreMachine.test p w hm R solve) rows point hpoint basis hlin hspan labels references hcut'
  refine ⟨k,point,basis,a,?_,hflag,hrank⟩
  simpa only [advance,transportInput,hcontext] using hstep

end ImpDichotomy.Complexity.CurrentPrimeLearningStepMachine

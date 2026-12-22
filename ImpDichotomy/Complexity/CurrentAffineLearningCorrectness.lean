import ImpDichotomy.Complexity.MachineCurrentAffineLearning

/-! # Exact current-coordinate equation output and rank descent

A detected outside probe forces target one. Thus a nonrejecting transported
cut strictly decreases the old matrix kernel rank, regardless of which
Boolean answers were obtained. Correct preservation of CSP solutions still
requires the separately identified source prime-extension bridge.
-/

namespace ImpDichotomy.Complexity.CurrentAffineLearningMachine

open CSP.FiniteFieldColumnElimination FiniteFieldRowMachine

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

def sourceEquation (alphabet : List F) (original : List F × C → Bool)
    (point : Fin n → F) (basis : Fin k → Fin n → F) (context : C) : CSP.AffineLearning.AnchoredEquation F k :=
  (CSP.AffineLearning.learnEquation alphabet
    (fun z : Fin k → F => original (List.ofFn (AffineEquationTransport.parameterize point basis z),context))).1

theorem transportInput_canonical (alphabet : List F) (original : List F × C → Bool)
    (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (context : C) :
    transportInput alphabet original (canonicalContext point basis labels context)=
      AffineEquationTransportMachine.canonicalInput point basis labels
        (sourceEquation alphabet original point basis context).anchor
        (sourceEquation alphabet original point basis context).coefficients
        (sourceEquation alphabet original point basis context).target := by
  rw [transportInput,learned_canonical]
  rfl

theorem sourceEquation_target_one (alphabet : List F) (original : List F × C → Bool)
    (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (context : C)
    (hcut : needsCut original (canonicalContext point basis labels context)=true) :
    (sourceEquation alphabet original point basis context).target=1 := by
  have h:=learned_target_one alphabet original (canonicalContext point basis labels context) hcut
  rw [learned_canonical] at h
  exact h

theorem canonical_cut_rank_drop (alphabet : List F) (original : List F × C → Bool)
    (rows : List (Equation F n)) (point : Fin n → F) (hpoint : point∈FiniteFieldPinMachine.solutionSet rows)
    (basis : Fin k → Fin n → F) (hlin : LinearIndependent F basis)
    (hspan : Submodule.span F (Set.range basis)=FiniteFieldBasisMachine.kernel rows)
    (labels : Fin k → ℕ) (context : C)
    (hcut : needsCut original (canonicalContext point basis labels context)=true) :
    let equation:=sourceEquation alphabet original point basis context
    ∃ a : Fin n → F,
      let nextRows:=rows++[AffineEquationTransport.transportedRow point a equation.anchor equation.coefficients 1]
      AffineEquationStepMachine.run ((List.replicate n (),rows.map canonical),
        transportInput alphabet original (canonicalContext point basis labels context))=
        (true,((List.replicate n (),nextRows.map canonical),
          FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical))) ∧
      (((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true) ↔ Satisfiable nextRows) ∧
      ((FiniteFieldBasisMachine.output (List.replicate n (),nextRows.map canonical)).1.1=true →
        Module.finrank F (FiniteFieldBasisMachine.kernel nextRows)<Module.finrank F (FiniteFieldBasisMachine.kernel rows)) := by
  dsimp only
  rw [transportInput_canonical,sourceEquation_target_one alphabet original point basis labels context hcut]
  exact AffineEquationStepMachine.successful_step_rank_drop rows point hpoint basis hlin hspan labels
    (sourceEquation alphabet original point basis context).anchor
    (sourceEquation alphabet original point basis context).coefficients

end ImpDichotomy.Complexity.CurrentAffineLearningMachine

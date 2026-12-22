import ImpDichotomy.Complexity.MachineMaintainedPrimeCut

/-! # Nonzero-cut case guards and exact sparse equation semantics -/

namespace ImpDichotomy.CSP.AffineLearning

variable {F : Type} [Field F] [DecidableEq F] {k : ℕ}

theorem empty_oracle_coefficients (alphabet : List F) :
    (learnEquation alphabet (fun _:Fin k→F=>false)).1.coefficients=0 := by
  rw [learnEquation_first]
  simp only [outsideProbes,List.find?_cons,Bool.not_false,if_true]
  funext i
  change learnedCoefficient alphabet (fun _:Fin k→F=>false) 0 i=0
  unfold learnedCoefficient correction
  rw [(List.find?_eq_none).mpr (by intro a ha; simp)]

end ImpDichotomy.CSP.AffineLearning

namespace ImpDichotomy.Complexity.MaintainedPrimeCutMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n k : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem hasNonzero_needsCut (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (hn : hasNonzero p w hm alphabet solve context=true) :
    MaintainedPrimeLearningMachine.needsCut p w hm solve context=true := by
  apply Bool.eq_true_of_not_eq_false
  intro hf
  have hcoeff : (MaintainedPrimeLearningMachine.learned p w hm alphabet solve context).2.1=
      (MaintainedPrimeLearningMachine.declarations p context).map (fun _=>(0 : ZMod p)) := by
    simpa only [MaintainedPrimeLearningMachine.learned,AffineLearningMachine.fullEquation,
      show (AffineLearningMachine.outside (MaintainedPrimeParameterMachine.test p w hm solve)
        (MaintainedPrimeLearningMachine.declarations p context,context)).1=false from hf,
      Bool.false_eq_true,if_false,AffineLearningMachine.zero]
  obtain ⟨c,hc,hneq⟩ := (hasNonzero_eq_true_iff p w hm alphabet solve context).mp hn
  rw [hcoeff] at hc
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hc
  exact hneq heq.symm

theorem empty_slice_no_nonzero (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : MaintainedPrimeLearningMachine.selectedChart p context=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (hempty : ∀z : Fin k→ZMod p,MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)=false) :
    hasNonzero p w hm alphabet solve context=false := by
  have ho : (fun z : Fin k→ZMod p=>MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context))=(fun _=>false) := funext hempty
  have heq : (MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k).coefficients=0 := by
    unfold MaintainedPrimeLearningMachine.sourceEquation
    rw [ho]
    exact CSP.AffineLearning.empty_oracle_coefficients alphabet
  unfold hasNonzero
  rw [MaintainedPrimeLearningMachine.learned_canonical p w hm alphabet solve context point basis hchart]
  simp [AffineLearningMachine.encodeEquation,heq,List.all_eq_true]

theorem sparse_correct_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin (ActiveLinearCoordinateMachine.columns w hm p context.1.2).length→ZMod p)
    (basis : Fin k→Fin (ActiveLinearCoordinateMachine.columns w hm p context.1.2).length→ZMod p)
    (hlin : LinearIndependent (ZMod p) basis)
    (hchart : MaintainedPrimeLearningMachine.selectedChart p context=MaintainedPrimeLearningMachine.canonicalChart p point basis) :
    (sparse p w hm alphabet solve context).1=true ∧
      ∀(z : Fin k→ZMod p) (values : ∀q:ℕ,ℕ→ZMod q),
        (∀j,values p ((ActiveLinearCoordinateMachine.columns w hm p context.1.2).get j)=
          AffineEquationTransport.parameterize point basis z j) →
        (IndexedPrimeEquationMachine.Equation.Holds (sparse p w hm alphabet solve context).2 values ↔
          (MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k).Holds z) := by
  let equation := MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k
  obtain ⟨a,hout,hcorrect⟩ := AffineSparseEquationMachine.write_correct p
    (ActiveLinearCoordinateMachine.columns w hm p context.1.2).get point basis hlin (fun _=>0)
    equation.anchor equation.coefficients equation.target
  rw [List.ofFn_get] at hout
  have hs : sparse p w hm alphabet solve context=
      AffineSparseEquationMachine.write p (ActiveLinearCoordinateMachine.columns w hm p context.1.2,
        AffineEquationTransportMachine.canonicalInput point basis (fun _=>0)
          equation.anchor equation.coefficients equation.target) := by
    rw [sparse,MaintainedPrimeLearningMachine.transportInput_canonical p w hm alphabet solve context point basis hchart]
  rw [hs,hout]
  exact ⟨rfl,hcorrect⟩

end ImpDichotomy.Complexity.MaintainedPrimeCutMachine

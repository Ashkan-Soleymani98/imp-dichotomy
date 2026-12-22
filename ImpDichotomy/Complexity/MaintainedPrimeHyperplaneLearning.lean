import ImpDichotomy.Complexity.MaintainedPrimeCutCorrectness
import ImpDichotomy.Complexity.SparsePrimeRowCoordinates

/-!
# Actual nonzero eligibility for a genuine prime hyperplane

Constant full and empty slices are both ineligible. A nonzero affine
hyperplane, queried through a complete fixed field alphabet, produces
nonzero learned coefficients. These are statements about the actual
learner output, independent of new-matrix feasibility.
-/

namespace ImpDichotomy.CSP.AffineLearning

variable {F : Type} [Field F] [DecidableEq F] {k : ℕ}

theorem full_oracle_coefficients (alphabet : List F) :
    (learnEquation alphabet (fun _:Fin k→F=>true)).1.coefficients=0 := by
  rw [learnEquation_first]
  have hnone : (outsideProbes F k).find? (fun _:Fin k→F=>Bool.not true)=none := by
    apply List.find?_eq_none.mpr
    intro a ha
    simp
  rw [hnone]

theorem linearValue_surjective_of_ne_zero (c : Fin k→F) (hc : c≠0) :
    Function.Surjective (linearValue c) := by
  have hex : ∃i,c i≠0 := by
    by_contra h
    apply hc
    funext i
    simpa only [not_exists,not_not] using (not_exists.mp h i)
  obtain ⟨i,hci⟩ := hex
  intro b
  refine ⟨Pi.single i (b/c i),?_⟩
  have hsum : linearValue c (Pi.single i (b/c i))=c i*(b/c i) := by
    simp [linearValue,Pi.single_apply]
  rw [hsum]
  field_simp

theorem learnEquation_coefficients_ne_zero (alphabet : List F) (complete : ∀a,a∈alphabet)
    (oracle : (Fin k→F)→Bool) (c : Fin k→F) (b : F) (hc : c≠0)
    (horacle : ∀z,oracle z=true ↔ linearValue c z=b) :
    (learnEquation alphabet oracle).1.coefficients≠0 := by
  intro hzero
  obtain ⟨yes,hyes⟩ := linearValue_surjective_of_ne_zero c hc b
  obtain ⟨no,hno⟩ := linearValue_surjective_of_ne_zero c hc (b+1)
  have hy := (learnEquation_correct alphabet complete oracle c b horacle yes).mpr hyes
  have hn : ¬(learnEquation alphabet oracle).1.Holds no := by
    intro hn
    have he := (learnEquation_correct alphabet complete oracle c b horacle no).mp hn
    rw [hno] at he
    exact one_ne_zero (add_left_cancel (show b+1=b+0 by simpa using he))
  apply hn
  simpa only [AnchoredEquation.Holds,hzero,Pi.zero_apply,zero_mul,Finset.sum_const_zero] using hy

end ImpDichotomy.CSP.AffineLearning

namespace ImpDichotomy.Complexity.MaintainedPrimeCutMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n k : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem full_slice_no_nonzero (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : MaintainedPrimeLearningMachine.selectedChart p context=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (hfull : ∀z : Fin k→ZMod p,MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)=true) :
    hasNonzero p w hm alphabet solve context=false := by
  have ho : (fun z : Fin k→ZMod p=>MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context))=(fun _=>true) := funext hfull
  have heq : (MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k).coefficients=0 := by
    unfold MaintainedPrimeLearningMachine.sourceEquation
    rw [ho]
    exact CSP.AffineLearning.full_oracle_coefficients alphabet
  unfold hasNonzero
  rw [MaintainedPrimeLearningMachine.learned_canonical p w hm alphabet solve context point basis hchart]
  simp [AffineLearningMachine.encodeEquation,heq,List.all_eq_true]

theorem constant_slice_no_nonzero (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : MaintainedPrimeLearningMachine.selectedChart p context=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (answer : Bool) (hconstant : ∀z : Fin k→ZMod p,MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)=answer) :
    hasNonzero p w hm alphabet solve context=false := by
  cases answer
  · exact empty_slice_no_nonzero p w hm alphabet solve context point basis hchart hconstant
  · exact full_slice_no_nonzero p w hm alphabet solve context point basis hchart hconstant

theorem nonzero_hyperplane_hasNonzero (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (complete : ∀a,a∈alphabet) (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (point : Fin n→ZMod p) (basis : Fin k→Fin n→ZMod p)
    (hchart : MaintainedPrimeLearningMachine.selectedChart p context=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (c : Fin k→ZMod p) (b : ZMod p) (hc : c≠0)
    (horacle : ∀z : Fin k→ZMod p,MaintainedPrimeParameterMachine.test p w hm solve (List.ofFn z,context)=true ↔
      CSP.AffineLearning.linearValue c z=b) : hasNonzero p w hm alphabet solve context=true := by
  have hn : (MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k).coefficients≠0 :=
    CSP.AffineLearning.learnEquation_coefficients_ne_zero alphabet complete _ c b hc horacle
  have hex : ∃i,(MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k).coefficients i≠0 := by
    by_contra h
    apply hn
    funext i
    simpa only [not_exists,not_not] using (not_exists.mp h i)
  obtain ⟨i,hi⟩ := hex
  apply (hasNonzero_eq_true_iff p w hm alphabet solve context).mpr
  rw [MaintainedPrimeLearningMachine.learned_canonical p w hm alphabet solve context point basis hchart]
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩

theorem sparse_dense_holds_iff_parameter (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (hn : (ActiveLinearCoordinateMachine.columns w hm p context.1.2).Nodup)
    (point : Fin (ActiveLinearCoordinateMachine.columns w hm p context.1.2).length→ZMod p)
    (basis : Fin k→Fin (ActiveLinearCoordinateMachine.columns w hm p context.1.2).length→ZMod p)
    (hlin : LinearIndependent (ZMod p) basis)
    (hchart : MaintainedPrimeLearningMachine.selectedChart p context=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (z : Fin k→ZMod p) :
    CSP.FiniteFieldColumnElimination.Holds
      (PrimeSparseMatrixMachine.vectorEquation p (ActiveLinearCoordinateMachine.columns w hm p context.1.2)
        (sparse p w hm alphabet solve context).2) (AffineEquationTransport.parameterize point basis z) ↔
      (MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k).Holds z := by
  let equation := MaintainedPrimeLearningMachine.sourceEquation p w hm alphabet solve context k
  obtain ⟨a,ha,hflag,htag,hdense⟩ := AffineSparseEquationMachine.write_dense_spec p
    (ActiveLinearCoordinateMachine.columns w hm p context.1.2) hn point basis hlin (fun _=>0)
      equation.anchor equation.coefficients equation.target
  have hsparse : sparse p w hm alphabet solve context=AffineSparseEquationMachine.write p
      (ActiveLinearCoordinateMachine.columns w hm p context.1.2,
        AffineEquationTransportMachine.canonicalInput point basis (fun _=>0)
          equation.anchor equation.coefficients equation.target) := by
    rw [sparse,MaintainedPrimeLearningMachine.transportInput_canonical p w hm alphabet solve context point basis hchart]
  rw [hsparse,hdense]
  exact AffineEquationTransport.transportedRow_correct point a basis equation.anchor equation.coefficients equation.target ha z

end ImpDichotomy.Complexity.MaintainedPrimeCutMachine

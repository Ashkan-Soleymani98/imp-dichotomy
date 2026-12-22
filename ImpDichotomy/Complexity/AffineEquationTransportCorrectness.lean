import ImpDichotomy.Complexity.MachineAffineEquationTransport

/-! # Exact semantic output of the actual dual Gaussian transport program -/

namespace ImpDichotomy.Complexity.AffineEquationTransportMachine

open FiniteFieldRowMachine CSP.FiniteFieldColumnElimination

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

def canonicalInput (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ)
    (anchor c : Fin k → F) (target : F) : Input (F := F) :=
  (List.ofFn point,(List.ofFn (fun i => (labels i,List.ofFn (basis i))),
    (List.ofFn anchor,(List.ofFn c,target))))

theorem dualRows_ofFn (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (c : Fin k → F) :
    dualRows (List.ofFn (fun i => (labels i,List.ofFn (basis i))),List.ofFn c)=
      (AffineEquationTransport.dualRows basis c).map canonical := by
  rw [dualRows,RationalRowMachine.mapFrom_ofFn,AffineEquationTransport.dualRows,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [dualEntry,Nat.zero_add,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some,Function.comp_def,canonical]

theorem dualSystem_canonical (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ)
    (anchor c : Fin k → F) (target : F) :
    dualSystem (canonicalInput point basis labels anchor c target)=
      (List.replicate n (),(AffineEquationTransport.dualRows basis c).map canonical) := by
  simp only [dualSystem,canonicalInput,AffineEquationTransportMachine.basis,learnedCoefficients,dualRows_ofFn,List.map_const',List.length_ofFn]

theorem dualSolution_spec (point : Fin n → F) (basis : Fin k → Fin n → F) (hlin : LinearIndependent F basis)
    (labels : Fin k → ℕ) (anchor c : Fin k → F) (target : F) :
    ∃ a : Fin n → F,(∀ i,AffineEquationTransport.dot a (basis i)=c i) ∧
      dualSolution (canonicalInput point basis labels anchor c target)=(true,List.ofFn a) := by
  have hsat:=AffineEquationTransport.dualRows_satisfiable basis hlin c
  have hf:=(FiniteFieldPinMachine.findSolution_eq_true_iff (AffineEquationTransport.dualRows basis c)).mpr hsat
  obtain ⟨a,ha,hout⟩:=FiniteFieldPinMachine.findSolution_spec (AffineEquationTransport.dualRows basis c) hf
  refine ⟨a,?_,?_⟩
  · intro i
    have hi:=ha _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change AffineEquationTransport.dot (basis i) a=c i at hi
    rw [show AffineEquationTransport.dot (basis i) a=AffineEquationTransport.dot a (basis i) from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)] at hi
    exact hi
  · rw [dualSolution,dualSystem_canonical]
    exact hout

theorem transport_spec (point : Fin n → F) (basis : Fin k → Fin n → F) (hlin : LinearIndependent F basis)
    (labels : Fin k → ℕ) (anchor c : Fin k → F) (target : F) :
    ∃ a : Fin n → F,(∀ i,AffineEquationTransport.dot a (basis i)=c i) ∧
      transport (canonicalInput point basis labels anchor c target)=
        (true,canonical (AffineEquationTransport.transportedRow point a anchor c target)) := by
  obtain ⟨a,ha,hdual⟩:=dualSolution_spec point basis hlin labels anchor c target
  refine ⟨a,ha,?_⟩
  simp only [transport,globalTarget]
  rw [hdual]
  simp only [AffineEquationTransportMachine.point,AffineEquationTransportMachine.anchor,learnedCoefficients,AffineEquationTransportMachine.target,canonicalInput,
    FiniteFieldDotMachine.dot_ofFn,canonical,AffineEquationTransport.transportedRow,AffineEquationTransport.globalTarget]

theorem transport_correct (point : Fin n → F) (basis : Fin k → Fin n → F) (hlin : LinearIndependent F basis)
    (labels : Fin k → ℕ) (anchor c : Fin k → F) (target : F) :
    ∃ a : Fin n → F,
      transport (canonicalInput point basis labels anchor c target)=
        (true,canonical (AffineEquationTransport.transportedRow point a anchor c target)) ∧
      ∀ z : Fin k → F,Holds (AffineEquationTransport.transportedRow point a anchor c target)
          (AffineEquationTransport.parameterize point basis z) ↔
        (CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z := by
  obtain ⟨a,ha,hout⟩:=transport_spec point basis hlin labels anchor c target
  exact ⟨a,hout,AffineEquationTransport.transportedRow_correct point a basis anchor c target ha⟩

end ImpDichotomy.Complexity.AffineEquationTransportMachine

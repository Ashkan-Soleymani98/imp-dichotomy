import ImpDichotomy.Complexity.MaintainedPrimeLearningCorrectness

/-! # Literal parameterization in the original fixed mixed-prime coordinates -/

namespace ImpDichotomy.Complexity.MaintainedPrimeParameterMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine LinearSolutionImage
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n k : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem wordVector_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : MaintainedLinearChartMachine.Data)
    (point : Fin (columns w hm p raw).length→ZMod p)
    (basis : Fin k→Fin (columns w hm p raw).length→ZMod p)
    (hchart : MaintainedLinearChartMachine.lookup (charts,p)=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (z : Fin k→ZMod p) :
    wordVector p (columns w hm p raw).length (word p w hm (List.ofFn z,(charts,raw)))=
      ∑i : Fin k,z i • basis i := by
  have hd : directions p (charts,raw)=List.ofFn (fun j=>(0,List.ofFn (fun i=>(basis j i).val))) := by
    simp only [directions,hchart,MaintainedPrimeLearningMachine.canonicalChart,List.map_ofFn,Function.comp_def]
  funext j
  rw [word_eq_ofFn p w hm (List.ofFn z,(charts,raw))]
  simp only [wordVector,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some,ZMod.natCast_zmod_val,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hd,LinearParameterFibreMachine.combination,RationalRowMachine.mapFrom_ofFn,List.sum_ofFn]
  simp only [LinearParameterFibreMachine.contribution,Nat.zero_add,List.getElem?_ofFn,dif_pos,Fin.isLt,
    Option.getD_some,ZMod.natCast_zmod_val]

theorem probeVector_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m) (hp : p∈primePalette w hm)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : MaintainedLinearChartMachine.Data) (point : Fin (columns w hm p raw).length→ZMod p)
    (basis : Fin k→Fin (columns w hm p raw).length→ZMod p)
    (hchart : MaintainedLinearChartMachine.lookup (charts,p)=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (z : Fin k→ZMod p) :
    MaintainedLinearChartMachine.probeVector w hm P hclosed hne raw hraw charts
      (probe p w hm (List.ofFn z,(charts,raw)))=
      MaintainedLinearChartMachine.anchor w hm raw charts+Pi.single (⟨p,hp⟩ : primePalette w hm) (∑i : Fin k,z i • basis i) := by
  rw [probe,MaintainedLinearChartMachine.probeVector_direction w hm P hclosed hne raw hraw charts ⟨p,hp⟩]
  rw [wordVector_canonical p w hm raw charts point basis hchart]

theorem selected_parameterization (w : (Fin m→D)→D) (hm : 2 ≤ m) (hp : p∈primePalette w hm)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : MaintainedLinearChartMachine.Data) (point : Fin (columns w hm p raw).length→ZMod p)
    (basis : Fin k→Fin (columns w hm p raw).length→ZMod p)
    (hchart : MaintainedLinearChartMachine.lookup (charts,p)=MaintainedPrimeLearningMachine.canonicalChart p point basis)
    (z : Fin k→ZMod p) :
    MaintainedLinearChartMachine.probeVector w hm P hclosed hne raw hraw charts
      (probe p w hm (List.ofFn z,(charts,raw))) ⟨p,hp⟩=AffineEquationTransport.parameterize point basis z := by
  rw [probeVector_canonical p w hm hp P hclosed hne raw hraw charts point basis hchart,Pi.add_apply,Pi.single_eq_same]
  have ha : MaintainedLinearChartMachine.anchor w hm raw charts ⟨p,hp⟩=point := by
    funext i
    simp only [MaintainedLinearChartMachine.anchor,hchart,MaintainedPrimeLearningMachine.canonicalChart,wordVector,
      List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,ZMod.natCast_zmod_val]
  rw [ha]
  rfl

end ImpDichotomy.Complexity.MaintainedPrimeParameterMachine

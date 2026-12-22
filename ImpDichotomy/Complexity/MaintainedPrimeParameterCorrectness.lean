import ImpDichotomy.Complexity.MachineMaintainedPrimeParameters
import ImpDichotomy.Complexity.MaintainedLinearProbeCoverage

/-! # Exact supplied-direction combinations and smaller-fibre semantics -/

namespace ImpDichotomy.Complexity.MaintainedPrimeParameterMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine LinearSolutionImage
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem word_eq_ofFn (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Reference (D := D)) :
    word p w hm input=List.ofFn (fun i : Fin (columns w hm p input.2.2).length=>
      (LinearParameterFibreMachine.combination p (directions p input.2,(i.val,input.1))).val) := by
  have h := RationalRowMachine.mapFrom_ofFn (LinearParameterFibreMachine.wordEntry p)
    (directions p input.2,input.1) 0 (columns w hm p input.2.2).length (columns w hm p input.2.2).get
  rw [List.ofFn_get] at h
  simpa only [word,LinearParameterFibreMachine.wordEntry,Nat.zero_add] using h

theorem word_length (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Reference (D := D)) : (word p w hm input).length=(columns w hm p input.2.2).length := by
  rw [word_eq_ofFn,List.length_ofFn]

theorem wordVector_eq_sum (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Reference (D := D)) :
    wordVector p (columns w hm p input.2.2).length (word p w hm input)=
      ∑i : Fin (directions p input.2).length,input.1[i.val]?.getD 0 •
        wordVector p (columns w hm p input.2.2).length ((directions p input.2).get i).2 := by
  funext j
  rw [word_eq_ofFn]
  simp only [wordVector,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some,ZMod.natCast_zmod_val,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact LinearParameterFibreMachine.combination_eq_sum p _ j.val input.1

theorem wordVector_mem_directionSpan (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (input : List (ZMod p)×Reference (D := D)) (hp : p∈primePalette w hm) :
    wordVector p (columns w hm p input.2.2).length (word p w hm input)∈
      Submodule.span (ZMod p) (MaintainedLinearChartMachine.directionSet w hm input.2.2 input.2.1 ⟨p,hp⟩) := by
  rw [wordVector_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  have hword : ((directions p input.2).get i).2∈(MaintainedLinearChartMachine.lookup (input.2.1,p)).2 := by
    obtain ⟨word,hw,heq⟩ := List.mem_map.mp (List.get_mem (directions p input.2) i)
    rw [←heq]
    exact hw
  exact Submodule.subset_span ⟨_,hword,rfl⟩

theorem test_correct_of_smaller (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀c∈cs,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀x∈P.vars,1 < (P.domains x).card →
      AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (reference query : ScopedInstanceMachine.Data (D := D)) (href : ScopedInstanceMachine.Represents P reference)
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (charts : MaintainedLinearChartMachine.Data) (parameters : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    test p w hm solve (parameters,((charts,reference),query))=true ↔
      ∃ψ∈(LinearTemplateFibreMachine.withConstraints P cs hscope).Solutions,∀x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=assignmentFromValues w hm P hclosed hne
          (MaintainedLinearChartMachine.values w hm (probe p w hm (parameters,(charts,reference)),(charts,reference))) x :=
  MaintainedLinearChartMachine.test_correct_of_smaller w hm hw P hclosed hne cs hscope hbound htables hmax hproper
    reference query href hquery charts (probe p w hm (parameters,(charts,reference))) solve hIH

end ImpDichotomy.Complexity.MaintainedPrimeParameterMachine

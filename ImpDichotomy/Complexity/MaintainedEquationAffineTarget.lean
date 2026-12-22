import ImpDichotomy.Complexity.MaintainedEquationChartCorrectness
import ImpDichotomy.Complexity.MaintainedLinearProbeCoverage

/-!
# Regenerated chart target is exactly the current matrix solution product

The points and directions come from the actual all-prime Gaussian outputs.
This identifies the maintained source-image invariant with satisfaction of
the literal retained sparse equation store; no original-solution lifting is
assumed.
-/

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open MaintainedLinearChartMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance targetPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem wordVector_encoded {p n : ℕ} [NeZero p] (v : Fin n→ZMod p) :
    LinearSolutionImage.wordVector p n (List.ofFn (fun i=>(v i).val))=v := by
  funext i
  simp only [LinearSolutionImage.wordVector,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,ZMod.natCast_zmod_val]

theorem anchor_canonical {k : ℕ} (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (data : MaintainedLinearChartMachine.Data) (q : primePalette w hm)
    (point : Fin (columns w hm q.val raw).length→ZMod q.val)
    (basis : Fin k→Fin (columns w hm q.val raw).length→ZMod q.val)
    (hchart : lookup (data,q.val)=MaintainedPrimeLearningMachine.canonicalChart q.val point basis) :
    anchor w hm raw data q=point := by
  change LinearSolutionImage.wordVector q.val _ (lookup (data,q.val)).1=point
  rw [hchart]
  exact wordVector_encoded point

theorem directionSet_canonical {k : ℕ} (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (data : MaintainedLinearChartMachine.Data) (q : primePalette w hm)
    (point : Fin (columns w hm q.val raw).length→ZMod q.val)
    (basis : Fin k→Fin (columns w hm q.val raw).length→ZMod q.val)
    (hchart : lookup (data,q.val)=MaintainedPrimeLearningMachine.canonicalChart q.val point basis) :
    directionSet w hm raw data q=Set.range basis := by
  ext v
  change (∃word∈(lookup (data,q.val)).2,LinearSolutionImage.wordVector q.val _ word=v) ↔ _
  rw [hchart]
  simp only [MaintainedPrimeLearningMachine.canonicalChart,List.mem_ofFn]
  constructor
  · rintro ⟨word,⟨i,rfl⟩,heq⟩
    exact ⟨i,(wordVector_encoded (basis i)).symm.trans heq⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,wordVector_encoded (basis i)⟩

theorem mem_affineTarget_iff (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (hg : allGaussian w hm input=true) (v : LinearSolutionImage.Space w hm input.2) :
    v∈affineTarget w hm input.2 (charts w hm input) ↔
      ∀q : primePalette w hm,v q∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q) := by
  have hs (q : primePalette w hm) :
      v q-anchor w hm input.2 (charts w hm input) q∈Submodule.span (ZMod q.val)
        (directionSet w hm input.2 (charts w hm input) q) ↔
        v q∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q) := by
    obtain ⟨k,point,basis,hchart,hpoint,hlin,hspan,hcount⟩ := charts_canonical w hm input q
      ((allGaussian_eq_true_iff w hm input).mp hg q)
    rw [anchor_canonical w hm input.2 (charts w hm input) q point basis hchart,
      directionSet_canonical w hm input.2 (charts w hm input) q point basis hchart,hspan]
    exact (FiniteFieldBasisMachine.solution_iff_sub_kernel (fieldRows w hm input q) point hpoint (v q)).symm
  exact forall_congr' hs

theorem affineTarget_eq_solutionProduct (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (hg : allGaussian w hm input=true) :
    affineTarget w hm input.2 (charts w hm input)=
      {v | ∀q : primePalette w hm,v q∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q)} := by
  ext v
  exact mem_affineTarget_iff w hm input hg v

theorem subset_affineTarget_iff (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (hg : allGaussian w hm input=true) (S : Set (LinearSolutionImage.Space w hm input.2)) :
    S⊆affineTarget w hm input.2 (charts w hm input) ↔
      ∀v∈S,∀q : primePalette w hm,v q∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q) := by
  rw [affineTarget_eq_solutionProduct w hm input hg]
  rfl

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

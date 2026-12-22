import ImpDichotomy.Algorithm.SolutionBasisSearch
import ImpDichotomy.LinearAlgebra.KernelBasis

/-!
# Outside-span witnesses from pinned nonzero-evaluation queries

The program scans the executable spanning rows of the selected evaluations'
common kernel. It keeps the first row admitting a nonzero solution, then uses
the fixed-row pinning search to recover an actual assignment.

All row generation, scanning, and pinning are executable under the supplied
evaluation function and Boolean oracle. Realizing that oracle by polynomial
ideal membership, and establishing binary machine time, remain separate tasks.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.LinearAlgebra

variable {X D : Type} {N : ℕ}

/-- It suffices to test the executable finite spanning list of the common kernel. -/
theorem mem_rowSpan_iff_kernelRows_zero (rows : List (Row N)) (v : Row N) :
    v ∈ rowSpan rows ↔ ∀ q ∈ kernelRows rows, rowDot q v = 0 := by
  constructor
  · intro hv q hq
    have hqkernel : q ∈ commonKernel rows := by
      rw [← rowSpan_kernelRows]
      exact row_mem_rowSpan hq
    rw [rowDot_comm q v]
    exact hqkernel v hv
  · intro hzero
    apply (mem_rowSpan_iff_annihilates_commonKernel rows v).mpr
    intro q hq
    rw [rowDot_comm v q]
    apply rowDot_eq_zero_of_mem_rowSpan (kernelRows rows) v q hzero
    rwa [rowSpan_kernelRows]

def outsideKernelScan (eval : (X → D) → Row N)
    (oracle : Row N → List (X × D) → Bool) (selected : List (X → D)) :
    Option (Row N) × ℕ :=
  firstSupported (fun q => oracle q []) (kernelRows (selected.map eval))

theorem outsideKernelScan_calls_le (eval : (X → D) → Row N)
    (oracle : Row N → List (X × D) → Bool) (selected : List (X → D)) :
    (outsideKernelScan eval oracle selected).2 ≤ N := by
  have h := firstSupported_calls_le (fun q => oracle q []) (kernelRows (selected.map eval))
  simpa only [outsideKernelScan, kernelRows_length] using h

variable [DecidableEq X]

/-- Recover a witness after choosing one fixed kernel-row query. The second
component counts Boolean oracle calls inside this search. -/
def outsideWitnessSearch (eval : (X → D) → Row N) (alphabet : List D)
    (default : D) (vars : List X) (oracle : Row N → List (X × D) → Bool)
    (selected : List (X → D)) : Option (X → D) × ℕ :=
  let scan := outsideKernelScan eval oracle selected
  match scan.1 with
  | none => (none, scan.2)
  | some q =>
    let found := witnessSearch alphabet default vars (oracle q)
    (found.1, scan.2 + found.2)

def outsideFinder (eval : (X → D) → Row N) (alphabet : List D)
    (default : D) (vars : List X) (oracle : Row N → List (X × D) → Bool) :
    List (X → D) → Option (X → D) :=
  fun selected => (outsideWitnessSearch eval alphabet default vars oracle selected).1

theorem outsideWitnessSearch_calls_le (eval : (X → D) → Row N) (alphabet : List D)
    (default : D) (vars : List X) (oracle : Row N → List (X × D) → Bool)
    (selected : List (X → D)) :
    (outsideWitnessSearch eval alphabet default vars oracle selected).2 ≤
      N + (vars.length * alphabet.length + 1) := by
  have hscan := outsideKernelScan_calls_le eval oracle selected
  cases hq : (outsideKernelScan eval oracle selected).1 with
  | none =>
    simp only [outsideWitnessSearch, hq]
    omega
  | some q =>
    have hfound := witnessSearch_calls_le alphabet default vars (oracle q)
    simp only [outsideWitnessSearch, hq]
    omega

section Correctness

variable (eval : (X → D) → Row N) (R : Set (X → D))
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (oracle : Row N → List (X × D) → Bool)
    (horacle : ∀ q pins, oracle q pins = true ↔
      HasPinnedWitness {φ ∈ R | rowDot q (eval φ) ≠ 0} pins)

include hall hvars horacle

theorem outsideFinder_some_sound (selected : List (X → D)) (φ : X → D)
    (h : outsideFinder eval alphabet default vars oracle selected = some φ) :
    φ ∈ R ∧ eval φ ∉ selectedEvaluationSpan eval selected := by
  cases hq : (outsideKernelScan eval oracle selected).1 with
  | none => simp [outsideFinder, outsideWitnessSearch, hq] at h
  | some q =>
    have hselected := firstSupported_some (fun q => oracle q [])
      (kernelRows (selected.map eval)) q hq
    have hwitness : (witnessSearch alphabet default vars (oracle q)).1 = some φ := by
      simpa only [outsideFinder, outsideWitnessSearch, hq] using h
    have hφ := witnessSearch_sound alphabet hall default vars hvars
      {ψ ∈ R | rowDot q (eval ψ) ≠ 0} (oracle q) (horacle q) φ hwitness
    refine ⟨hφ.1, ?_⟩
    intro hin
    exact hφ.2 ((mem_rowSpan_iff_kernelRows_zero (selected.map eval) (eval φ)).mp hin q hselected.1)

theorem outsideFinder_none_implies_scan_none (selected : List (X → D))
    (h : outsideFinder eval alphabet default vars oracle selected = none) :
    (outsideKernelScan eval oracle selected).1 = none := by
  cases hq : (outsideKernelScan eval oracle selected).1 with
  | none => rfl
  | some q =>
    have hselected := firstSupported_some (fun q => oracle q [])
      (kernelRows (selected.map eval)) q hq
    obtain ⟨φ, hφ, _⟩ := (horacle q []).mp hselected.2
    obtain ⟨ψ, hψ, hfound⟩ := witnessSearch_complete alphabet hall default vars hvars
      {ψ ∈ R | rowDot q (eval ψ) ≠ 0} (oracle q) (horacle q) ⟨φ, hφ⟩
    simp only [outsideFinder, outsideWitnessSearch, hq, hfound] at h
    contradiction

theorem outsideFinder_none_complete (selected : List (X → D))
    (h : outsideFinder eval alphabet default vars oracle selected = none) :
    ∀ φ ∈ R, eval φ ∈ selectedEvaluationSpan eval selected := by
  have hscan := outsideFinder_none_implies_scan_none eval R alphabet hall default vars hvars oracle
    horacle selected h
  intro φ hφ
  apply (mem_rowSpan_iff_kernelRows_zero (selected.map eval) (eval φ)).mpr
  intro q hq
  by_contra hnonzero
  have htest : oracle q [] = true := by
    apply (horacle q []).mpr
    exact ⟨φ, ⟨hφ, hnonzero⟩, by simp [ExtendsPins]⟩
  obtain ⟨q', hq'⟩ := firstSupported_complete (fun q => oracle q [])
    (kernelRows (selected.map eval)) ⟨q, hq, htest⟩
  change (outsideKernelScan eval oracle selected).1 = some q' at hq'
  rw [hscan] at hq'
  contradiction

/-- A concrete finder satisfying the entire greedy basis-search contract,
constructed from pinned nonzero-evaluation queries. -/
theorem outsideFinder_correct :
    OutsideFinderCorrect eval R (outsideFinder eval alphabet default vars oracle) := {
  some_sound := outsideFinder_some_sound eval R alphabet hall default vars hvars oracle horacle
  none_complete := outsideFinder_none_complete eval R alphabet hall default vars hvars oracle horacle
}

end Correctness

/-- The full terminating outer loop now takes the pinned nonzero oracle directly. -/
def solutionBasisSearchFromOracle (eval : (X → D) → Row N) (alphabet : List D)
    (default : D) (vars : List X) (oracle : Row N → List (X × D) → Bool) :
    SolutionBasisResult (X → D) :=
  solutionBasisSearch N (outsideFinder eval alphabet default vars oracle)

theorem solutionBasisSearchFromOracle_correct (eval : (X → D) → Row N) (R : Set (X → D))
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (oracle : Row N → List (X × D) → Bool)
    (horacle : ∀ q pins, oracle q pins = true ↔
      HasPinnedWitness {φ ∈ R | rowDot q (eval φ) ≠ 0} pins) :
    (∀ φ ∈ (solutionBasisSearchFromOracle eval alphabet default vars oracle).assignments, φ ∈ R) ∧
      EvaluationIndependent eval (solutionBasisSearchFromOracle eval alphabet default vars oracle).assignments ∧
      selectedEvaluationSpan eval (solutionBasisSearchFromOracle eval alphabet default vars oracle).assignments =
        solutionEvaluationSpace eval R ∧
      (solutionBasisSearchFromOracle eval alphabet default vars oracle).assignments.length ≤ N := by
  have hfind := outsideFinder_correct eval R alphabet hall default vars hvars oracle horacle
  have hcorrect := solutionBasisSearch_correct eval R (outsideFinder eval alphabet default vars oracle) hfind
  exact ⟨hcorrect.1, hcorrect.2.1,
    solutionBasisSearch_span eval R (outsideFinder eval alphabet default vars oracle) hfind,
    solutionBasisSearch_length_le eval R (outsideFinder eval alphabet default vars oracle) hfind⟩

end ImpDichotomy.Algorithm

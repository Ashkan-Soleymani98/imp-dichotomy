import ImpDichotomy.Complexity.MaintainedEquationChartCorrectness
import ImpDichotomy.Complexity.SparsePrimeRowCoordinates

/-! # Actual mixed-prime kernel-rank measure and single-prime append descent -/

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary IndexedPrimeEquationMachine
open CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance rankPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

def append (input : Input (D := D)) (e : IndexedPrimeEquationMachine.Equation) : Input (D := D) := (input.1++[e],input.2)

theorem fieldRows_append_other (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (e : IndexedPrimeEquationMachine.Equation) (q r : primePalette w hm) (he : e.1=q.val) (hrq : r≠q) :
    fieldRows w hm (append input e) r=fieldRows w hm input r := by
  have hqr : q.val≠r.val := fun h=>hrq (Subtype.ext h.symm)
  simp only [fieldRows,data,append,PrimeSparseMatrixMachine.equations,List.filter_append,List.filter_cons,List.filter_nil,
    PrimeSparseMatrixMachine.hasPrime,he,hqr,decide_false,Bool.false_eq_true,if_false,List.append_nil]

theorem fieldRows_append_same (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (e : IndexedPrimeEquationMachine.Equation) (q : primePalette w hm) (he : e.1=q.val) :
    fieldRows w hm (append input e) q=fieldRows w hm input q++
      [PrimeSparseMatrixMachine.vectorEquation q.val (ActiveLinearCoordinateMachine.columns w hm q.val input.2) e] := by
  simp only [fieldRows,data,append,PrimeSparseMatrixMachine.equations,List.filter_append,List.filter_cons,List.filter_nil,
    PrimeSparseMatrixMachine.hasPrime,he,decide_true,if_true,List.map_append,List.map_cons,List.map_nil]

noncomputable def primeRank (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) : ℕ :=
  Module.finrank (ZMod q.val) (FiniteFieldBasisMachine.kernel (fieldRows w hm input q))

noncomputable def rank (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) : ℕ :=
  ∑q : primePalette w hm,primeRank w hm input q

theorem rank_drop_of_prime_drop (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (e : IndexedPrimeEquationMachine.Equation) (q : primePalette w hm) (he : e.1=q.val)
    (hdrop : primeRank w hm (append input e) q < primeRank w hm input q) :
    rank w hm (append input e) < rank w hm input := by
  apply Finset.sum_lt_sum
  · intro r hr
    by_cases hrq : r=q
    · subst r
      exact Nat.le_of_lt hdrop
    · have hrows := fieldRows_append_other w hm input e q r he hrq
      unfold primeRank
      rw [hrows]
      exact Nat.le_refl _
  · exact ⟨q,Finset.mem_univ _,hdrop⟩

theorem primeRank_le_columns (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm) :
    primeRank w hm input q≤(ActiveLinearCoordinateMachine.columns w hm q.val input.2).length := by
  have h := Submodule.finrank_le (FiniteFieldBasisMachine.kernel (fieldRows w hm input q))
  simpa only [Module.finrank_fin_fun] using h

theorem rank_le_fixed_slots (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :
    rank w hm input≤(primePalette w hm).card*(input.2.1.length*blockWidth w hm) := by
  calc
    rank w hm input≤∑q : primePalette w hm,(ActiveLinearCoordinateMachine.columns w hm q.val input.2).length :=
      Finset.sum_le_sum (fun q _=>primeRank_le_columns w hm input q)
    _≤∑_q : primePalette w hm,input.2.1.length*blockWidth w hm :=
      Finset.sum_le_sum (fun q _=>ActiveLinearCoordinateMachine.columns_length_le w hm q.val input.2)
    _=_ := by simp

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

import ImpDichotomy.Complexity.MachineAffineSparseEquation
import ImpDichotomy.Complexity.PrimeSparseMatrixCorrectness

/-! # Exact dense coefficients of a cut on distinct binary column names -/

namespace ImpDichotomy.Complexity.PrimeSparseMatrixMachine

open IndexedPrimeEquationMachine
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime] {n k : ℕ}

theorem coefficient_ofFn (columns : Fin n→ℕ) (hinj : Function.Injective columns)
    (a : Fin n→ZMod p) (i : Fin n) :
    coefficient p (List.ofFn (fun j=>(columns j,(a j).val)),columns i)=a i := by
  simp only [coefficient,List.map_ofFn,List.sum_ofFn,Function.comp_def,contribution]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hne : columns j≠columns i := fun h=>hji (hinj h)
    exact if_neg hne
  · simp

theorem vectorEquation_of_terms (columns : List ℕ) (hn : columns.Nodup)
    (rhs : ZMod p) (a : Fin columns.length→ZMod p) :
    vectorEquation p columns (p,(rhs.val,List.ofFn (fun j=>(columns.get j,(a j).val))))=(rhs,a) := by
  apply Prod.ext
  · simp only [vectorEquation,ZMod.natCast_zmod_val]
  · funext i
    exact coefficient_ofFn p columns.get (List.nodup_iff_injective_get.mp hn) a i

end ImpDichotomy.Complexity.PrimeSparseMatrixMachine

namespace ImpDichotomy.Complexity.AffineSparseEquationMachine

open CSP.FiniteFieldColumnElimination

variable (p : ℕ) [Fact p.Prime] {k : ℕ}

theorem write_dense_spec (columns : List ℕ) (hn : columns.Nodup)
    (point : Fin columns.length→ZMod p) (basis : Fin k→Fin columns.length→ZMod p)
    (hlin : LinearIndependent (ZMod p) basis) (labels : Fin k→ℕ) (anchor c : Fin k→ZMod p) (target : ZMod p) :
    ∃a : Fin columns.length→ZMod p,(∀i,AffineEquationTransport.dot a (basis i)=c i) ∧
      (write p (columns,AffineEquationTransportMachine.canonicalInput point basis labels anchor c target)).1=true ∧
      (write p (columns,AffineEquationTransportMachine.canonicalInput point basis labels anchor c target)).2.1=p ∧
      PrimeSparseMatrixMachine.vectorEquation p columns
        (write p (columns,AffineEquationTransportMachine.canonicalInput point basis labels anchor c target)).2=
          AffineEquationTransport.transportedRow point a anchor c target := by
  obtain ⟨a,ha,hout⟩ := write_spec p columns.get point basis hlin labels anchor c target
  rw [List.ofFn_get] at hout
  refine ⟨a,ha,?_,?_,?_⟩
  · rw [hout]
  · rw [hout]
  · rw [hout]
    exact PrimeSparseMatrixMachine.vectorEquation_of_terms p columns hn _ a

end ImpDichotomy.Complexity.AffineSparseEquationMachine

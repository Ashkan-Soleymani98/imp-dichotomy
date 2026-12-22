import ImpDichotomy.Algorithm.OrderedPolynomialCoordinates
import ImpDichotomy.Complexity.MachineIndexedPolynomial

/-! # Sparse polynomial interpretation of explicitly ordered coefficient rows -/

namespace ImpDichotomy.Algorithm

open Complexity LinearAlgebra OrderedPolynomialCoordinates

variable {n d M : ℕ}

def orderedCoefficientQuery (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) : SparsePolynomial (Fin n) d :=
  ⟨List.ofFn (fun i =>
    { coefficient := RationalCoefficient.ofRat (r i)
      factors := (e i).val.toMultiset.sort (· ≤ ·)
      degree_le := by simpa only [Multiset.length_sort,Finsupp.card_toMultiset] using (e i).property })⟩

theorem coeff_orderedCoefficientQuery (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) (i : Fin M) :
    (orderedCoefficientQuery e r).toMvPolynomial.coeff (e i).val=r i := by
  classical
  have hexp : (orderedCoefficientQuery e r).toMvPolynomial =
      ∑ j : Fin M, MvPolynomial.monomial (e j).val (r j) := by
    simp only [orderedCoefficientQuery,SparsePolynomial.toMvPolynomial,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    change MvPolynomial.C (RationalCoefficient.ofRat (r j)).value *
      monomialPolynomial ((e j).val.toMultiset.sort (· ≤ ·)) = _
    rw [RationalCoefficient.value_ofRat,monomialPolynomial_eq_monomial,Multiset.sort_eq,
      Finsupp.toMultiset_toFinsupp,MvPolynomial.C_mul_monomial,mul_one]
  rw [hexp,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (e j).val≠(e i).val := fun h => hji (e.injective (Subtype.ext h))
    simp [hne]
  · simp

theorem orderedCoefficientQuery_toMvPolynomial (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    (orderedCoefficientQuery e r).toMvPolynomial=polynomialMap e r := by
  apply MvPolynomial.ext
  intro α
  by_cases hα:α.degree≤d
  · let a : BoundedMonomial (Fin n) d := ⟨α,hα⟩
    have h := coeff_orderedCoefficientQuery e r (e.symm a)
    have h' := coeff_polynomialMap e r (e.symm a)
    simp only [Equiv.apply_symm_apply] at h h'
    exact h.trans h'.symm
  · have hz (f : MvPolynomial (Fin n) ℚ) (hf : f.totalDegree≤d) : f.coeff α=0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro h
      exact hα ((MvPolynomial.le_totalDegree h).trans hf)
    rw [hz _ (SparsePolynomial.totalDegree_toMvPolynomial_le _),hz _ (degree_polynomialMap e r)]

theorem erase_orderedCoefficientQuery (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    (orderedCoefficientQuery e r).terms.map IndexedPolynomialMachine.prepareTerm =
      List.ofFn (fun i => (RationalCoefficient.ofRat (r i),monomialData (e i))) := by
  simp only [orderedCoefficientQuery,List.map_ofFn]
  rfl

end ImpDichotomy.Algorithm

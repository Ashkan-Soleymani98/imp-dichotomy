import ImpDichotomy.Algorithm.FiniteIndicatorIndices
import Mathlib.Data.Fintype.Powerset

/-! # The exact projection-sampling bound in Supplement A.3

There is one local assignment per subset and value assignment. Grouping by
support cardinality gives the binomial sum, including the empty support and
empty domain. The actual duplicate-free indicator enumeration has exactly
this length; tuple candidate overcounts do not enter the sample bound.
-/

namespace ImpDichotomy.Algorithm

open Reconstruction
open scoped BigOperators

variable {D : Type} [Fintype D] {n k : ℕ}

noncomputable def indicatorByCardinality (r : ℕ) :
    IndicatorCoordinate (Fin n) D r ≃
      ((j : Fin (r+1))×(S : {S : Finset (Fin n) // S.card=j.val})×(S.val→D)) where
  toFun c := ⟨⟨c.1.val.card,by have := c.1.property; omega⟩,⟨c.1.val,rfl⟩,c.2⟩
  invFun c := ⟨⟨c.2.1.val,by rw [c.2.1.property]; exact Nat.le_of_lt_succ c.1.isLt⟩,c.2.2⟩
  left_inv := by intro c; rfl
  right_inv := by
    rintro ⟨⟨j,hj⟩,⟨S,hS⟩,a⟩
    dsimp only at hS
    subst j
    rfl

noncomputable def projectionSampleCount (n k r : ℕ) : ℕ :=
  ∑j : Fin (min r n+1),n.choose j.val*k^j.val

theorem indicatorCoordinate_cardinality (domain : D≃Fin k) (r : ℕ) :
    Fintype.card (IndicatorCoordinate (Fin n) D r)=∑j : Fin (r+1),n.choose j.val*k^j.val := by
  classical
  rw [Fintype.card_congr (indicatorByCardinality (D := D) (n := n) r),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_sigma]
  have hterm (S : {S : Finset (Fin n) // S.card=j.val}) : Fintype.card (S.val→D)=k^j.val := by
    rw [Fintype.card_fun,Fintype.card_coe,domainIndex_card domain,S.property]
  simp_rw [hterm]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset_len]
  simp only [Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem projectionSampleCount_eq_sum (n k r : ℕ) :
    projectionSampleCount n k r=∑j : Fin (r+1),n.choose j.val*k^j.val := by
  unfold projectionSampleCount
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>n.choose j*k^j) (min r n+1),
    Fin.sum_univ_eq_sum_range (fun j : ℕ=>n.choose j*k^j) (r+1)]
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left r n) 1))
  intro j hj hnot
  have hjr : j≤r := by have := Finset.mem_range.mp hj; omega
  have hmin : min r n<j := by
    have hh : ¬ j < min r n + 1 := fun hj=>hnot (Finset.mem_range.mpr hj)
    omega
  have hn : n<j := by omega
  rw [Nat.choose_eq_zero_of_lt hn,zero_mul]

theorem finiteIndicatorCoordinates_length_exact (domain : D≃Fin k) (r : ℕ) :
    (finiteIndicatorCoordinates (n := n) domain r).length=projectionSampleCount n k r := by
  have h := Fintype.card_congr (finiteIndicatorCoordinateEquiv (n := n) domain r)
  simp only [Fintype.card_fin] at h
  rw [←h,projectionSampleCount_eq_sum,indicatorCoordinate_cardinality domain r]

end ImpDichotomy.Algorithm

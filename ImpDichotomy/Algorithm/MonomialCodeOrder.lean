import ImpDichotomy.Algorithm.OrderedMonomialIndices
import ImpDichotomy.Complexity.MachineMonomialOrder
import ImpDichotomy.Complexity.MachineMonomialCodes

/-! # Exact grlex and divisibility contracts for binary monomial words -/

namespace ImpDichotomy.Algorithm

open Complexity
open scoped MonomialOrder

variable {n d : ℕ}

theorem monomialData_count (α : BoundedMonomial (Fin n) d) (i : Fin n) :
    (monomialData α).count i.val=α.val i := by
  rw [monomialData,List.count_map_of_injective _ _ Fin.val_injective i]
  rw [← Multiset.coe_count,Multiset.sort_eq,Finsupp.count_toMultiset]

theorem monomialData_mem_bound (α : BoundedMonomial (Fin n) d) {i : ℕ} (hi : i ∈ monomialData α) : i<n := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact j.isLt

theorem monomialData_count_outside (α : BoundedMonomial (Fin n) d) {k : ℕ} (hk : n ≤ k) :
    (monomialData α).count k = 0 :=
  List.count_eq_zero.mpr (fun h => (Nat.not_lt.mpr hk) (monomialData_mem_bound α h))

theorem monomialData_length_exact (α : BoundedMonomial (Fin n) d) :
    (monomialData α).length=α.val.degree := by
  simp only [monomialData,List.length_map,Multiset.length_sort,Finsupp.card_toMultiset]
  rfl

theorem monomialData_divides (α β : BoundedMonomial (Fin n) d) :
    NatCountMachine.divides (monomialData α,monomialData β)=true ↔ α.val≤β.val := by
  rw [NatCountMachine.divides_eq_true]
  constructor
  · intro h i
    simpa only [monomialData_count] using h i.val
  · intro h i
    by_cases hi:i<n
    · exact (monomialData_count α ⟨i,hi⟩).trans_le ((h ⟨i,hi⟩).trans_eq (monomialData_count β ⟨i,hi⟩).symm)
    · simp only [monomialData_count_outside α (Nat.le_of_not_gt hi),monomialData_count_outside β (Nat.le_of_not_gt hi),le_refl]

theorem monomialData_lex_lt (α β : BoundedMonomial (Fin n) d) :
    toLex (MonomialOrderMachine.exponent (monomialData α)) <
      toLex (MonomialOrderMachine.exponent (monomialData β)) ↔ toLex α.val<toLex β.val := by
  simp only [Finsupp.lex_lt_iff,ofLex_toLex,MonomialOrderMachine.exponent_apply]
  constructor
  · rintro ⟨i,heq,hlt⟩
    have hi:i<n := by
      by_contra h
      rw [monomialData_count_outside α (Nat.le_of_not_gt h),monomialData_count_outside β (Nat.le_of_not_gt h)] at hlt
      exact (lt_irrefl 0) hlt
    refine ⟨⟨i,hi⟩,?_,?_⟩
    · intro j hj
      simpa only [monomialData_count] using heq j.val hj
    · rw [monomialData_count α ⟨i,hi⟩,monomialData_count β ⟨i,hi⟩] at hlt
      exact hlt
  · rintro ⟨i,heq,hlt⟩
    refine ⟨i.val,?_,?_⟩
    · intro j hj
      have hjn:j<n := hj.trans i.isLt
      rw [monomialData_count α ⟨j,hjn⟩,monomialData_count β ⟨j,hjn⟩]
      exact heq ⟨j,hjn⟩ hj
    · simpa only [monomialData_count] using hlt

theorem monomialData_lex_le (α β : BoundedMonomial (Fin n) d) :
    toLex (MonomialOrderMachine.exponent (monomialData α)) ≤
      toLex (MonomialOrderMachine.exponent (monomialData β)) ↔ toLex α.val≤toLex β.val := by
  rw [le_iff_eq_or_lt,le_iff_eq_or_lt,monomialData_lex_lt]
  apply or_congr ?_ Iff.rfl
  simp only [toLex_inj]
  constructor
  · intro h
    ext i
    have hh:=congrArg (fun f : ℕ →₀ ℕ => f i.val) h
    simpa only [MonomialOrderMachine.exponent_apply,monomialData_count] using hh
  · intro h
    have heq : α=β := Subtype.ext h
    rw [heq]

theorem monomialData_descending (α β : BoundedMonomial (Fin n) d) :
    MonomialOrderMachine.Descending (monomialData α) (monomialData β) ↔
      monomialDescending MonomialOrder.degLex α β := by
  rw [MonomialOrderMachine.Descending,MonomialOrderMachine.descending_eq_true]
  change toDegLex _≤toDegLex _ ↔ toDegLex β.val≤toDegLex α.val
  simp only [Finsupp.DegLex.le_iff,ofDegLex_toDegLex,MonomialOrderMachine.exponent_degree,
    monomialData_length_exact,monomialData_lex_le]

theorem orderedMonomials_data (d : ℕ) :
    (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).map monomialData =
      ((finiteMonomials n d).map monomialData).insertionSort MonomialOrderMachine.Descending := by
  exact List.map_insertionSort (r := monomialDescending MonomialOrder.degLex)
    (s := MonomialOrderMachine.Descending) monomialData (finiteMonomials n d)
    (fun α _ β _ => (monomialData_descending α β).symm)

end ImpDichotomy.Algorithm

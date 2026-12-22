import ImpDichotomy.Algorithm.FiniteIndicatorIndices
import ImpDichotomy.MonomialCardinality

/-! # Polynomial-size explicit bounded-monomial coordinates

Enumerate tuples of lengths zero through the fixed degree, turn each tuple
into its multiplicity function, and deduplicate. Completeness is proved by
sorting the multiplicity multiset. The resulting coordinate count is exactly
the binomial number; no `(d+1)^n` exponent-function enumeration is executed.
-/

namespace ImpDichotomy.Algorithm

open scoped BigOperators

variable {n d : ℕ}

instance boundedMonomialDecidableEq : DecidableEq (BoundedMonomial (Fin n) d) := by
  unfold BoundedMonomial
  infer_instance

def tupleMonomial {j : ℕ} (a : Fin j → Fin n) (h:j≤d) : BoundedMonomial (Fin n) d :=
  ⟨(List.ofFn a : Multiset (Fin n)).toFinsupp,by
    change ((List.ofFn a : Multiset (Fin n)).toFinsupp.sum (fun _ => id)) ≤ d
    simpa only [Multiset.toFinsupp_sum_eq,Multiset.coe_card,List.length_ofFn] using h⟩

def monomialCandidates (n d : ℕ) : List (BoundedMonomial (Fin n) d) :=
  (List.finRange (d+1)).flatMap (fun j =>
    (localTuples (List.finRange n) j.val).map (fun a => tupleMonomial a (Nat.le_of_lt_succ j.isLt)))

def finiteMonomials (n d : ℕ) : List (BoundedMonomial (Fin n) d) := (monomialCandidates n d).dedup

theorem finiteMonomials_nodup (n d : ℕ) : (finiteMonomials n d).Nodup := List.nodup_dedup _

theorem finiteMonomials_complete (n d : ℕ) (α : BoundedMonomial (Fin n) d) : α∈finiteMonomials n d := by
  let xs := α.val.toMultiset.sort (· ≤ ·)
  have hlen : xs.length≤d := by
    rw [Multiset.length_sort,Finsupp.card_toMultiset]
    exact α.property
  let j : Fin (d+1) := ⟨xs.length,by omega⟩
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨j,by simp,?_⟩
  apply List.mem_map.mpr
  refine ⟨xs.get,localTuples_complete (List.finRange n) (by intro x; simp) _ _,?_⟩
  apply Subtype.ext
  change ((List.ofFn xs.get : List (Fin n)) : Multiset (Fin n)).toFinsupp=α.val
  rw [List.ofFn_get]
  change ((α.val.toMultiset.sort (· ≤ ·) : List (Fin n)) : Multiset (Fin n)).toFinsupp=α.val
  rw [Multiset.sort_eq,Finsupp.toMultiset_toFinsupp]

def finiteMonomialIndex (n d : ℕ) : BoundedMonomial (Fin n) d ≃ Fin (finiteMonomials n d).length :=
  (List.Nodup.getEquivOfForallMemList (finiteMonomials n d) (finiteMonomials_nodup n d)
    (finiteMonomials_complete n d)).symm

theorem finiteMonomials_length (n d : ℕ) : (finiteMonomials n d).length=(n+d).choose d := by
  have h := Fintype.card_congr (finiteMonomialIndex n d)
  simpa only [card_boundedMonomial,Fintype.card_fin] using h.symm

/-- The sorted factor word retains all multiplicities. -/
def monomialData (α : BoundedMonomial (Fin n) d) : List ℕ :=
  (α.val.toMultiset.sort (· ≤ ·)).map Fin.val

theorem monomialData_injective : Function.Injective (monomialData (n := n) (d := d)) := by
  intro α β h
  apply Subtype.ext
  have hl := (List.map_injective_iff.mpr Fin.val_injective) h
  have hm := congrArg (fun xs : List (Fin n) => (xs : Multiset (Fin n))) hl
  dsimp only at hm
  rw [Multiset.sort_eq,Multiset.sort_eq] at hm
  simpa only [Finsupp.toMultiset_toFinsupp] using congrArg Multiset.toFinsupp hm

theorem tupleMonomial_data {j : ℕ} (a : Fin j → Fin n) (h:j≤d) :
    monomialData (tupleMonomial a h)=(List.ofFn (fun i => (a i).val)).insertionSort (· ≤ ·) := by
  unfold monomialData tupleMonomial
  rw [Multiset.toFinsupp_toMultiset,Multiset.coe_sort,List.mergeSort_eq_insertionSort]
  simpa only [List.map_ofFn] using List.map_insertionSort (r := (· ≤ ·))
    (s := (· ≤ ·)) Fin.val (List.ofFn a) (by intro x _ y _; rfl)

theorem monomialData_length (α : BoundedMonomial (Fin n) d) : (monomialData α).length≤d := by
  simpa only [monomialData,List.length_map,Multiset.length_sort,Finsupp.card_toMultiset] using α.property

theorem listExponent_evaluation {X : Type} [DecidableEq X] (xs : List X) (value : X → ℚ) :
    (xs.map value).prod=(xs : Multiset X).toFinsupp.prod (fun x k => value x^k) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,ih]
    rw [show ((x :: xs : List X) : Multiset X)=({x}:Multiset X)+(xs:Multiset X) from rfl,
      Multiset.toFinsupp_add,Multiset.toFinsupp_singleton]
    rw [Finsupp.prod_add_index' (by intro y; exact pow_zero _) (by intro y a b; exact pow_add _ _ _)]
    simp

end ImpDichotomy.Algorithm

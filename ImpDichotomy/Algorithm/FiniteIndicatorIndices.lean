import ImpDichotomy.Algorithm.FiniteScopeIndices
import ImpDichotomy.Algorithm.RankMembership

/-!
# Executable global indicator coordinates on numbered variables

Supports are generated from tuples of lengths `0` through `d`, followed by
deduplication. This enumerates at most `sum j≤d, n^j` candidates, rather than
all subsets of the variable set. Local positional assignment indices then
enumerate the indicator coordinates. Every index equivalence uses the actual
complete duplicate-free list; no classical finite enumeration is used.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra
open scoped BigOperators

variable {n k : ℕ} {D : Type}

def tupleSupport {j : ℕ} (a : Fin j → Fin n) : Finset (Fin n) := Finset.univ.image a

theorem tupleSupport_card_le {j : ℕ} (a : Fin j → Fin n) : (tupleSupport a).card ≤ j := by
  simpa only [tupleSupport, Finset.card_univ, Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := a)

def boundedTupleSupport (d : ℕ) (j : Fin (d + 1)) (a : Fin j.val → Fin n) : SmallSupport (Fin n) d :=
  ⟨tupleSupport a, (tupleSupport_card_le a).trans (Nat.le_of_lt_succ j.isLt)⟩

def supportCandidates (n d : ℕ) : List (SmallSupport (Fin n) d) :=
  (List.finRange (d + 1)).flatMap (fun j =>
    (localTuples (List.finRange n) j.val).map (boundedTupleSupport d j))

def finiteSupports (n d : ℕ) : List (SmallSupport (Fin n) d) := (supportCandidates n d).dedup

theorem tupleSupport_scope_decode (S : Finset (Fin n)) :
    tupleSupport (fun i : Fin S.card => ((finiteScopeIndex S).symm i).val) = S := by
  ext x
  simp only [tupleSupport, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((finiteScopeIndex S).symm i).property
  · intro hx
    exact ⟨finiteScopeIndex S ⟨x, hx⟩,
      congrArg (fun y : S => y.val) ((finiteScopeIndex S).symm_apply_apply ⟨x, hx⟩)⟩

theorem finiteSupports_complete (d : ℕ) (S : SmallSupport (Fin n) d) : S ∈ finiteSupports n d := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  let j : Fin (d + 1) := ⟨S.val.card, by have h := S.property; omega⟩
  refine ⟨j, by simp, ?_⟩
  apply List.mem_map.mpr
  refine ⟨fun i : Fin S.val.card => ((finiteScopeIndex S.val).symm i).val,
    localTuples_complete (List.finRange n) (by intro x; simp) _ _, ?_⟩
  exact Subtype.ext (tupleSupport_scope_decode S.val)

theorem finiteSupports_nodup (n d : ℕ) : (finiteSupports n d).Nodup := List.nodup_dedup _

theorem supportCandidates_length (n d : ℕ) :
    (supportCandidates n d).length = ∑ j : Fin (d + 1), n ^ j.val := by
  simp only [supportCandidates, List.length_flatMap, List.length_map, localTuples_length, List.length_finRange]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- A polynomial bound in `n` for fixed `d`, also correct for `n = 0`. -/
theorem finiteSupports_length_le (n d : ℕ) :
    (finiteSupports n d).length ≤ ∑ j : Fin (d + 1), n ^ j.val := by
  exact (List.dedup_sublist (supportCandidates n d)).length_le.trans_eq (supportCandidates_length n d)

def finiteSupportIndex (n d : ℕ) : SmallSupport (Fin n) d ≃ Fin (finiteSupports n d).length :=
  (List.Nodup.getEquivOfForallMemList (finiteSupports n d) (finiteSupports_nodup n d)
    (finiteSupports_complete d)).symm

def indicatorCoordinateCandidates (domain : D ≃ Fin k) (d : ℕ) :
    List (IndicatorCoordinate (Fin n) D d) :=
  (finiteSupports n d).flatMap (fun S => List.ofFn (fun i : Fin (k ^ S.val.card) =>
    ⟨S, (finiteAssignmentIndex domain S.val).symm i⟩))

def finiteIndicatorCoordinates (domain : D ≃ Fin k) (d : ℕ) :
    List (IndicatorCoordinate (Fin n) D d) := by
  letI := indexedDomainDecidableEq domain
  exact (indicatorCoordinateCandidates domain d).dedup

theorem finiteIndicatorCoordinates_nodup (domain : D ≃ Fin k) (d : ℕ) :
    (finiteIndicatorCoordinates (n := n) domain d).Nodup := by
  letI := indexedDomainDecidableEq domain
  exact List.nodup_dedup _

theorem finiteIndicatorCoordinates_complete (domain : D ≃ Fin k) (d : ℕ)
    (c : IndicatorCoordinate (Fin n) D d) : c ∈ finiteIndicatorCoordinates domain d := by
  letI := indexedDomainDecidableEq domain
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨c.1, finiteSupports_complete d c.1, List.mem_ofFn.mpr ?_⟩
  exact ⟨finiteAssignmentIndex domain c.1.val c.2,
    congrArg (fun a => (⟨c.1, a⟩ : IndicatorCoordinate (Fin n) D d))
      ((finiteAssignmentIndex domain c.1.val).symm_apply_apply c.2)⟩

def finiteIndicatorCoordinateEquiv (domain : D ≃ Fin k) (d : ℕ) :
    IndicatorCoordinate (Fin n) D d ≃ Fin (finiteIndicatorCoordinates (n := n) domain d).length := by
  letI := indexedDomainDecidableEq domain
  exact (List.Nodup.getEquivOfForallMemList (finiteIndicatorCoordinates domain d)
    (finiteIndicatorCoordinates_nodup domain d) (finiteIndicatorCoordinates_complete domain d)).symm

/-- Flattening uses the actual computed coordinate list. -/
def finiteIndicatorCoordinatesEquiv (domain : D ≃ Fin k) (d : ℕ) :
    Row (finiteIndicatorCoordinates (n := n) domain d).length ≃ₗ[ℚ] IndicatorSpace (Fin n) D d := by
  let e := finiteIndicatorCoordinateEquiv (n := n) domain d
  exact {
    toFun := fun v S a => v (e ⟨S, a⟩)
    invFun := fun z i => z (e.symm i).1 (e.symm i).2
    left_inv := by intro v; funext i; simp
    right_inv := by
      intro z
      funext S a
      exact congrArg (fun c : IndicatorCoordinate (Fin n) D d => z c.1 c.2) (e.symm_apply_apply ⟨S, a⟩)
    map_add' := by intro u v; rfl
    map_smul' := by intro q v; rfl
  }

theorem indicatorCoordinateCandidates_length (domain : D ≃ Fin k) (d : ℕ) :
    (indicatorCoordinateCandidates (n := n) domain d).length =
      ((finiteSupports n d).map (fun S => k ^ S.val.card)).sum := by
  simp [indicatorCoordinateCandidates, List.length_flatMap]

theorem finiteIndicatorCoordinates_length_le_candidates (domain : D ≃ Fin k) (d : ℕ) :
    (finiteIndicatorCoordinates (n := n) domain d).length ≤
      ((finiteSupports n d).map (fun S => k ^ S.val.card)).sum := by
  letI := indexedDomainDecidableEq domain
  exact (List.dedup_sublist (indicatorCoordinateCandidates (n := n) domain d)).length_le.trans_eq
    (indicatorCoordinateCandidates_length domain d)

theorem listWeightSum_le_length_mul {A : Type} (xs : List A) (weight : A → ℕ) (bound : ℕ)
    (h : ∀ x ∈ xs, weight x ≤ bound) : (xs.map weight).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm] using Nat.add_le_add (h x List.mem_cons_self) htail

/-- A uniform polynomial column bound, including the empty-domain case. -/
theorem finiteIndicatorCoordinates_length_le (domain : D ≃ Fin k) (d : ℕ) :
    (finiteIndicatorCoordinates (n := n) domain d).length ≤
      (∑ j : Fin (d + 1), n ^ j.val) * (k + 1) ^ d := by
  have hweight (S : SmallSupport (Fin n) d) : k ^ S.val.card ≤ (k + 1) ^ d :=
    (Nat.pow_le_pow_left (Nat.le_succ k) S.val.card).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) S.property)
  exact (finiteIndicatorCoordinates_length_le_candidates domain d).trans
    ((listWeightSum_le_length_mul (finiteSupports n d) (fun S => k ^ S.val.card)
      ((k + 1) ^ d) (fun S _ => hweight S)).trans
      (Nat.mul_le_mul_right _ (finiteSupports_length_le n d)))

end ImpDichotomy.Algorithm

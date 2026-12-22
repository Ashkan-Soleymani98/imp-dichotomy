import ImpDichotomy.CSP.RelationCoordinateCharts
import ImpDichotomy.Algebra.MinimalAbsorption

/-!
# Actual three-coordinate slices

All other coordinates are fixed at an explicit tuple. Idempotence
preserves these constants. Full deletion projections give actual full
pair projections of the slice, and coordinate determination descends to
its two indicated functional directions.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {r : ℕ}

def threeSliceRow (base : ∀ i, A i) (p q k : I) (a : A p) (b : A q) (c : A k) : ∀ i, A i :=
  Function.update (Function.update (Function.update base p a) q b) k c

@[simp] theorem threeSliceRow_last (base : ∀ i, A i) (p q k : I)
    (a : A p) (b : A q) (c : A k) : threeSliceRow base p q k a b c k = c := by
  simp [threeSliceRow]

theorem threeSliceRow_middle (base : ∀ i, A i) (p q k : I) (hqk : q ≠ k)
    (a : A p) (b : A q) (c : A k) : threeSliceRow base p q k a b c q = b := by
  simp [threeSliceRow, hqk]

theorem threeSliceRow_first (base : ∀ i, A i) (p q k : I) (hpq : p ≠ q) (hpk : p ≠ k)
    (a : A p) (b : A q) (c : A k) : threeSliceRow base p q k a b c p = a := by
  simp [threeSliceRow, hpq, hpk]

theorem threeSliceRow_update_middle (base : ∀ i, A i) (p q k : I) (hqk : q ≠ k)
    (a : A p) (b b' : A q) (c : A k) :
    Function.update (threeSliceRow base p q k a b c) q b' = threeSliceRow base p q k a b' c := by
  unfold threeSliceRow
  rw [Function.update_comm hqk.symm, Function.update_idem]

theorem threeSliceRow_update_first (base : ∀ i, A i) (p q k : I)
    (hpq : p ≠ q) (hpk : p ≠ k) (a a' : A p) (b : A q) (c : A k) :
    Function.update (threeSliceRow base p q k a b c) p a' = threeSliceRow base p q k a' b c := by
  unfold threeSliceRow
  rw [Function.update_comm hpk.symm, Function.update_comm hpq.symm, Function.update_idem]

def threeSlice (base : ∀ i, A i) (p q k : I) (R : Set (∀ i, A i)) : Set ((A p × A q) × A k) :=
  {u | threeSliceRow base p q k u.1.1 u.1.2 u.2 ∈ R}

theorem threeSlice_compatible (w : ∀ i, (Fin r → A i) → A i)
    (hid : ∀ i, IsIdempotent (w i)) (base : ∀ i, A i) (p q k : I)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) :
    CompatibleRelation (Algebra.productOperation (w p) (w q)) (w k) (threeSlice base p q k R) := by
  intro a c hac
  have h := hR (fun n => threeSliceRow base p q k (a n).1 (a n).2 (c n)) hac
  have heq : threeSliceRow base p q k (w p (fun n => (a n).1))
      (w q (fun n => (a n).2)) (w k c) =
      productOperation w (fun n => threeSliceRow base p q k (a n).1 (a n).2 (c n)) := by
    funext i
    by_cases hik : i = k
    · subst i
      simp [threeSliceRow, productOperation]
    · by_cases hiq : i = q
      · subst i
        simp [threeSliceRow, productOperation, hik]
      · by_cases hip : i = p
        · subst i
          simp [threeSliceRow, productOperation, hik, hiq]
        · simp only [threeSliceRow, Function.update_of_ne hik, Function.update_of_ne hiq,
            Function.update_of_ne hip, productOperation]
          exact (hid i (base i)).symm
  change threeSliceRow base p q k (w p (fun n => (a n).1))
    (w q (fun n => (a n).2)) (w k c) ∈ R
  exact heq.symm ▸ h

theorem HasFullDeletionProjections.threeSlice_pair_first_second
    {R : Set (∀ i, A i)} (hR : HasFullDeletionProjections R) (base : ∀ i, A i) (p q k : I)
    (a : A p) (b : A q) : ∃ c, ((a, b), c) ∈ threeSlice base p q k R := by
  have hmem : threeSliceRow base p q k a b (base k) ∈ deletionCylinder R k :=
    (hR k).symm ▸ Set.mem_univ _
  obtain ⟨c, hc⟩ := (mem_deletionCylinder_iff _ k).mp hmem
  refine ⟨c, ?_⟩
  simpa only [threeSliceRow, Function.update_idem] using hc

theorem HasFullDeletionProjections.threeSlice_pair_first_last
    {R : Set (∀ i, A i)} (hR : HasFullDeletionProjections R) (base : ∀ i, A i) (p q k : I)
    (hqk : q ≠ k) (a : A p) (c : A k) : ∃ b, ((a, b), c) ∈ threeSlice base p q k R := by
  have hmem : threeSliceRow base p q k a (base q) c ∈ deletionCylinder R q :=
    (hR q).symm ▸ Set.mem_univ _
  obtain ⟨b, hb⟩ := (mem_deletionCylinder_iff _ q).mp hmem
  refine ⟨b, ?_⟩
  rw [threeSliceRow_update_middle base p q k hqk] at hb
  exact hb

theorem HasFullDeletionProjections.threeSlice_pair_second_last
    {R : Set (∀ i, A i)} (hR : HasFullDeletionProjections R) (base : ∀ i, A i) (p q k : I)
    (hpq : p ≠ q) (hpk : p ≠ k) (b : A q) (c : A k) :
    ∃ a, ((a, b), c) ∈ threeSlice base p q k R := by
  have hmem : threeSliceRow base p q k (base p) b c ∈ deletionCylinder R p :=
    (hR p).symm ▸ Set.mem_univ _
  obtain ⟨a, ha⟩ := (mem_deletionCylinder_iff _ p).mp hmem
  refine ⟨a, ?_⟩
  rw [threeSliceRow_update_first base p q k hpq hpk] at ha
  exact ha

end ImpDichotomy.CSP.Relations

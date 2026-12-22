import ImpDichotomy.CSP.SumClosedCosets

/-!
# Finite sum-closed relations are cosets without global idempotence

A nonempty finite relation closed under an `m`-ary sum, `m ≥ 2`, is an
actual additive coset even if that sum is not idempotent on its entire
ambient group.  Fixing the other inputs gives a binary translated addition.
Finite cancellation supplies zero and inverses after translating again.
This handles source prime factors ignored by the parameter homomorphism.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Finite G] {k : ℕ}

theorem zero_mem_of_nonempty_add_closed {S : Set G} (hne : S.Nonempty)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) : (0 : G) ∈ S := by
  obtain ⟨a, ha⟩ := hne
  let shift : S → S := fun x => ⟨x.val + a, hadd x.val x.property a ha⟩
  have hinj : Function.Injective shift := by
    intro x y heq
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val heq)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨a, ha⟩
  have hsum : x.val + a = a := congrArg Subtype.val hx
  have hxzero : x.val = 0 := add_right_cancel (show x.val + a = 0 + a by simpa only [zero_add] using hsum)
  exact hxzero ▸ x.property

omit [Finite G] in
theorem exists_binary_sum_offset (hk : 2 ≤ k) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (a : G) (ha : a ∈ R) :
    ∃ c : G, ∀ x ∈ R, ∀ y ∈ R, x + y + c ∈ R := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [i, j] at hv
    omega
  let c : G := ∑ q : Fin k, if q = i ∨ q = j then 0 else a
  refine ⟨c, ?_⟩
  intro x hx y hy
  let v : Fin k → G := fun q =>
    (if q = i then x else 0) + (if q = j then y else 0) +
      (if q = i ∨ q = j then 0 else a)
  have hv : ∀ q, v q ∈ R := by
    intro q
    by_cases hqi : q = i
    · have hqj : q ≠ j := fun h => hij (hqi.symm.trans h)
      simpa only [v, if_pos hqi, if_neg hqj, if_pos (Or.inl hqi), add_zero] using hx
    · by_cases hqj : q = j
      · simpa only [v, if_neg hqi, if_pos hqj, if_pos (Or.inr hqj), zero_add, add_zero] using hy
      · simpa only [v, if_neg hqi, if_neg hqj, if_neg (not_or.mpr ⟨hqi, hqj⟩), zero_add] using ha
  have h := hR v hv
  simpa only [sumOperation, v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

/-- The coset is based at the specified actual member; the ambient sum
operation is not required to be idempotent. -/
theorem exists_coset_at_of_sum_closed (hk : 2 ≤ k) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (a : G) (ha : a ∈ R) :
    ∃ H : AddSubgroup G, ∀ x : G, x ∈ R ↔ x - a ∈ H := by
  obtain ⟨c, hbinary⟩ := exists_binary_sum_offset hk hR a ha
  let S : Set G := {x | x - c ∈ R}
  have hSadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    intro x hx y hy
    have hm := hbinary (x - c) hx (y - c) hy
    have heq : (x - c) + (y - c) + c = (x + y) - c := by abel
    change (x + y) - c ∈ R
    exact heq ▸ hm
  have hSnonempty : S.Nonempty := ⟨a + c, by simpa only [S, Set.mem_setOf_eq, add_sub_cancel_right] using ha⟩
  have hSzero := zero_mem_of_nonempty_add_closed hSnonempty hSadd
  let M : AddSubmonoid G := {carrier := S, zero_mem' := hSzero, add_mem' := fun hx hy => hSadd _ hx _ hy}
  let H : AddSubgroup G := {
    carrier := S
    zero_mem' := hSzero
    add_mem' := M.add_mem
    neg_mem' := ImpDichotomy.CSP.PrimeAffine.AddSubmonoid.neg_mem_of_finite M
  }
  have htranslate (x : G) : x ∈ R ↔ x + c ∈ H := by
    change x ∈ R ↔ (x + c) - c ∈ R
    rw [add_sub_cancel_right]
  have hanchor : a + c ∈ H := (htranslate a).mp ha
  refine ⟨H, ?_⟩
  intro x
  constructor
  · intro hx
    have hm := H.sub_mem ((htranslate x).mp hx) hanchor
    convert hm using 1; abel
  · intro hx
    apply (htranslate x).mpr
    have hm := H.add_mem hx hanchor
    convert hm using 1; abel

end ImpDichotomy.CSP.PrimeAffine

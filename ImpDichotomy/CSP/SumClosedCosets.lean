import ImpDichotomy.Algebra.LinearAbsorption

/-!
# Finite sum-compatible relations are additive cosets

A zero-containing finite relation preserved by a sum operation of arity at
least two is an actual additive subgroup.  Finite cancellation supplies
additive inverses.  Translating any member of a nonempty relation then
identifies it with a coset, using the actual idempotence of the sum
operation.  This is the additive step in Zhuk Theorem 5.7.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Finite G] {k : ℕ}

theorem AddSubmonoid.neg_mem_of_finite (M : AddSubmonoid G) {a : G} (ha : a ∈ M) : -a ∈ M := by
  let shift : M → M := fun x => ⟨x.val + a, M.add_mem x.property ha⟩
  have hinj : Function.Injective shift := by
    intro x y hxy
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val hxy)
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨x, hx⟩ := hsurj ⟨0, M.zero_mem⟩
  have hsum : x.val + a = 0 := congrArg Subtype.val hx
  have heq : x.val = -a := eq_neg_of_add_eq_zero_left hsum
  exact heq ▸ x.property

def sumClosedSubgroup (hk : 2 ≤ k) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (hzero : (0 : G) ∈ R) :
    AddSubgroup G := by
  let M : AddSubmonoid G := {
    carrier := R
    zero_mem' := hzero
    add_mem' := fun ha hb => sumSubuniverse_add_mem hk hR hzero ha hb
  }
  exact {
    carrier := R
    zero_mem' := hzero
    add_mem' := M.add_mem
    neg_mem' := ImpDichotomy.CSP.PrimeAffine.AddSubmonoid.neg_mem_of_finite M
  }

@[simp]
theorem mem_sumClosedSubgroup (hk : 2 ≤ k) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (hzero : (0 : G) ∈ R) (a : G) :
    a ∈ sumClosedSubgroup hk hR hzero ↔ a ∈ R := Iff.rfl

def translatedRelation (R : Set G) (a : G) : Set G := {x | x + a ∈ R}

omit [Finite G] in
theorem translatedRelation_closed
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (a : G) :
    IsSubuniverse (sumOperation (G := G) (k := k)) (translatedRelation R a) := by
  intro v hv
  change sumShiftHom hid a (sumOperation v) ∈ R
  rw [(sumShiftHom hid a).map_operation]
  exact hR _ hv

def translatedSubgroup (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (a : G) (ha : a ∈ R) :
    AddSubgroup G :=
  sumClosedSubgroup hk (translatedRelation_closed hid hR a) (by simpa only [translatedRelation, Set.mem_setOf_eq, zero_add] using ha)

@[simp]
theorem mem_translatedSubgroup (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (a : G) (ha : a ∈ R) (x : G) :
    x ∈ translatedSubgroup hk hid hR a ha ↔ x + a ∈ R := Iff.rfl

theorem mem_iff_sub_mem_translatedSubgroup (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (a : G) (ha : a ∈ R) (x : G) :
    x ∈ R ↔ x - a ∈ translatedSubgroup hk hid hR a ha := by
  simp only [mem_translatedSubgroup, sub_add_cancel]

theorem exists_additive_coset_of_sumClosed (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {R : Set G}
    (hR : IsSubuniverse (sumOperation (G := G) (k := k)) R) (hne : R.Nonempty) :
    ∃ a ∈ R, ∃ H : AddSubgroup G, ∀ x : G, x ∈ R ↔ x - a ∈ H := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, ha, translatedSubgroup hk hid hR a ha,
    mem_iff_sub_mem_translatedSubgroup hk hid hR a ha⟩

end ImpDichotomy.CSP.PrimeAffine

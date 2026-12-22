import ImpDichotomy.CSP.KeyRelationCorners

/-!
# The literal first auxiliary-coordinate crossing in Zhuk 9.13

Switch an injectively enumerated finite set of coordinates one at a time.
If the original tuple is omitted and the final tuple is present, there is
an actual first coordinate whose switch enters the relation.  Switching
that one coordinate back leaves the relation.  Background coordinates,
including both bridge parameters, are preserved exactly.
-/

namespace ImpDichotomy.CSP.Relations.TupleCrossing

variable {I : Type} {A : I → Type} {t : ℕ} [DecidableEq I]

def prefixTuple (coords : Fin t → I) (a b : ∀ x, A x) (n : ℕ) : ∀ x, A x :=
  fun x => if ∃ r : Fin t, r.val < n ∧ coords r = x then b x else a x

theorem prefixTuple_zero (coords : Fin t → I) (a b : ∀ x, A x) :
    prefixTuple coords a b 0 = a := by
  funext x
  simp only [prefixTuple, Nat.not_lt_zero, false_and, exists_false, if_false]

theorem prefixTuple_end (coords : Fin t → I) (a b : ∀ x, A x)
    (houtside : ∀ x, x ∉ Set.range coords → a x = b x) :
    prefixTuple coords a b t = b := by
  funext x
  by_cases hx : x ∈ Set.range coords
  · obtain ⟨r, rfl⟩ := hx
    exact if_pos ⟨r, r.isLt, rfl⟩
  · have hno : ¬∃ r : Fin t, r.val < t ∧ coords r = x := by
      rintro ⟨r, _, hr⟩
      exact hx ⟨r, hr⟩
    exact (if_neg hno).trans (houtside x hx)

theorem prefixTuple_selected_before (coords : Fin t → I) (hinj : Function.Injective coords)
    (a b : ∀ x, A x) (r : Fin t) : prefixTuple coords a b r.val (coords r) = a (coords r) := by
  apply if_neg
  rintro ⟨q, hq, heq⟩
  have hqr := hinj heq
  subst q
  exact Nat.lt_irrefl _ hq

theorem prefixTuple_succ (coords : Fin t → I)
    (a b : ∀ x, A x) (r : Fin t) :
    prefixTuple coords a b (r.val + 1) =
      Function.update (prefixTuple coords a b r.val) (coords r) (b (coords r)) := by
  funext x
  by_cases hx : x = coords r
  · subst x
    rw [Function.update_self]
    exact if_pos ⟨r, by omega, rfl⟩
  · rw [Function.update_of_ne hx]
    have hcond : (∃ q : Fin t, q.val < r.val + 1 ∧ coords q = x) ↔
        ∃ q : Fin t, q.val < r.val ∧ coords q = x := by
      constructor
      · rintro ⟨q, hq, heq⟩
        have hne : q.val ≠ r.val := by
          intro h
          have hqr : q = r := Fin.ext h
          exact hx ((hqr ▸ heq).symm)
        exact ⟨q, by omega, heq⟩
      · rintro ⟨q, hq, heq⟩
        exact ⟨q, by omega, heq⟩
    simp only [prefixTuple, hcond]

theorem prefixTuple_succ_back (coords : Fin t → I) (hinj : Function.Injective coords)
    (a b : ∀ x, A x) (r : Fin t) :
    Function.update (prefixTuple coords a b (r.val + 1)) (coords r) (a (coords r)) =
      prefixTuple coords a b r.val := by
  rw [prefixTuple_succ coords, Function.update_idem]
  rw [← prefixTuple_selected_before coords hinj a b r, Function.update_eq_self]

theorem first_entry (coords : Fin t → I) (hinj : Function.Injective coords)
    (R : Set (∀ x, A x)) (a b : ∀ x, A x)
    (houtside : ∀ x, x ∉ Set.range coords → a x = b x) (ha : a ∉ R) (hb : b ∈ R) :
    ∃ r : Fin t, prefixTuple coords a b (r.val + 1) ∈ R ∧
      Function.update (prefixTuple coords a b (r.val + 1)) (coords r) (a (coords r)) ∉ R ∧
      prefixTuple coords a b (r.val + 1) (coords r) = b (coords r) := by
  classical
  let sat : ℕ → Prop := fun n => prefixTuple coords a b n ∈ R
  have hend : sat t := by
    change prefixTuple coords a b t ∈ R
    rw [prefixTuple_end coords a b houtside]
    exact hb
  have hex : ∃ n, sat n := ⟨t, hend⟩
  let n := Nat.find hex
  have hn : sat n := Nat.find_spec hex
  have hle : n ≤ t := Nat.find_min' hex hend
  have hpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have hzero : sat 0 := hn0 ▸ hn
    change prefixTuple coords a b 0 ∈ R at hzero
    rw [prefixTuple_zero] at hzero
    exact ha hzero
  let r : Fin t := ⟨n - 1, by omega⟩
  have heq : r.val + 1 = n := by simp only [r]; omega
  refine ⟨r, ?_, ?_, ?_⟩
  · change sat (r.val + 1)
    rwa [heq]
  · rw [prefixTuple_succ_back coords hinj]
    exact Nat.find_min hex (by change n - 1 < n; omega)
  · rw [prefixTuple_succ coords, Function.update_self]

end ImpDichotomy.CSP.Relations.TupleCrossing

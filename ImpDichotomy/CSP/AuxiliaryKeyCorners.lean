import ImpDichotomy.CSP.FiniteTupleCrossings
import ImpDichotomy.CSP.StableCoverSymmetry

/-!
# Two actual stable-cover failures from an auxiliary-coordinate scan

The omitted diagonal tuple, its admitted off-diagonal modification, and
the admitted collapsed-auxiliary tuple produce the two coordinate
failures required in source 8.23.  The second failure is selected by the
proved finite first-entry argument.  The key-tuple theorem then produces
one omitted key tuple with actual repairs in both coordinates.
-/

namespace ImpDichotomy.CSP.Relations.TupleCrossing

open Algebra

variable {I : Type} {A : I → Type} {t k : ℕ} [DecidableEq I] [∀ x, Finite (A x)]
  {w : ∀ x, (Fin k → A x) → A x} (D : ∀ x, Set (A x))

theorem auxiliary_cover_failure (coords : Fin t → I) (hinj : Function.Injective coords)
    (R : Set (∀ x, D x)) (a b : ∀ x, D x)
    (houtside : ∀ x, x ∉ Set.range coords → a x = b x) (ha : a ∉ R) (hb : b ∈ R)
    (c : ∀ r, OperationCongruence (w (coords r)))
    (hc : ∀ r, IsIrreducibleCongruence (c r))
    (hpairs : ∀ r, ((a (coords r)).val, (b (coords r)).val) ∈ chosenStableCover (hc r)) :
    ∃ r : Fin t, ∃ v ∈ R,
      Function.update v (coords r) (a (coords r)) ∉ R ∧
      ((v (coords r)).val, (a (coords r)).val) ∈ chosenStableCover (hc r) := by
  obtain ⟨r, hv, hfail, heq⟩ := first_entry coords hinj R a b houtside ha hb
  refine ⟨r, prefixTuple coords a b (r.val + 1), hv, hfail, ?_⟩
  rw [heq]
  exact chosenStableCover_symm (hc r) (hpairs r)

theorem key_two_cover_repairs (coords : Fin t → I) (hinj : Function.Injective coords)
    (R : Set (∀ x, D x)) (hkey : IsKey R) (a b : ∀ x, D x)
    (houtside : ∀ x, x ∉ Set.range coords → a x = b x) (ha : a ∉ R) (hb : b ∈ R)
    (u : I) (hu : u ∉ Set.range coords) (alt : D u)
    (hoff : Function.update a u alt ∈ R)
    (c : OperationCongruence (w u)) (hc : IsIrreducibleCongruence c)
    (hleft : ((a u).val, alt.val) ∈ chosenStableCover hc)
    (d : ∀ r, OperationCongruence (w (coords r)))
    (hd : ∀ r, IsIrreducibleCongruence (d r))
    (hpairs : ∀ r, ((a (coords r)).val, (b (coords r)).val) ∈ chosenStableCover (hd r)) :
    (alt.val, (a u).val) ∈ chosenStableCover hc ∧
      ∃ r : Fin t, u ≠ coords r ∧ ∃ v ∈ R,
        Function.update v (coords r) (a (coords r)) ∉ R ∧
        ((v (coords r)).val, (a (coords r)).val) ∈ chosenStableCover (hd r) ∧
        ∃ β : ∀ x, D x, β ∉ R ∧ ∃ x : D u, ∃ y : D (coords r),
          Function.update β u x ∈ R ∧ Function.update β (coords r) y ∈ R := by
  obtain ⟨r, v, hv, hfail, hpair⟩ := auxiliary_cover_failure D coords hinj R a b houtside ha hb d hd hpairs
  have hback : Function.update (Function.update a u alt) u (a u) ∉ R := by
    rw [Function.update_idem, Function.update_eq_self]
    exact ha
  obtain ⟨β, hβ, x, y, hx, hy⟩ := hkey.common_two_repairs u (coords r) hoff hv hback hfail
  exact ⟨chosenStableCover_symm hc hleft, r, fun heq => hu ⟨r, heq.symm⟩,
    v, hv, hfail, hpair, β, hβ, x, y, hx, hy⟩

end ImpDichotomy.CSP.Relations.TupleCrossing

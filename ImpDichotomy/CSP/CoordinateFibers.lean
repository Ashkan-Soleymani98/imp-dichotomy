import ImpDichotomy.CSP.CoordinateStability

/-! # Actual coordinate-repair fibers and their congruence classes -/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}

def coordinateFiber (R : Set (∀ q, A q)) (a : ∀ q, A q) (i : I) : Set (A i) :=
  {b | Function.update a i b ∈ R}

theorem coordinateFiber_eq_class {w : ∀ q, (Fin k → A q) → A q}
    {R : Set (∀ q, A q)} (a : ∀ q, A q) (i : I)
    (hrect : RectangularAt R i) {c : OperationCongruence (w i)}
    (hfork : coordinateFork R i = congruencePairs c)
    {base : A i} (hbase : base ∈ coordinateFiber R a i) :
    coordinateFiber R a i = {b | c.setoid.r base b} := by
  ext b
  constructor
  · intro hb
    have hf := coordinateFork_of_updates (R := R) a i hbase hb
    rw [hfork] at hf
    exact hf
  · intro hb
    have hf : (base, b) ∈ coordinateFork R i := by rw [hfork]; exact hb
    have hmem := hrect (Function.update a i base) hbase b (by
      simpa only [Function.update_self] using hf)
    simpa only [Function.update_idem] using hmem

theorem coordinateFiber_closed {w : ∀ q, (Fin k → A q) → A q}
    {R : Set (∀ q, A q)} (a : ∀ q, A q) (i : I)
    (hrect : RectangularAt R i) {c : OperationCongruence (w i)}
    (hfork : coordinateFork R i = congruencePairs c) (hw : IsIdempotent (w i))
    {base : A i} (hbase : base ∈ coordinateFiber R a i) :
    IsSubuniverse (w i) (coordinateFiber R a i) := by
  rw [coordinateFiber_eq_class a i hrect hfork hbase]
  intro rows hrows
  have h := c.compatible (fun _ => base) rows hrows
  rwa [hw base] at h

theorem coordinateFiber_cover_pair {R : Set (∀ q, A q)} (a : ∀ q, A q) (i : I)
    {δ : Set (A i × A i)} (hstable : StableBinary (coordinateFork R i) δ)
    {base : A i} (hbase : base ∈ coordinateFiber R a i) (hpair : (a i, base) ∈ δ)
    {b : A i} (hb : b ∈ coordinateFiber R a i) : (a i, b) ∈ δ :=
  hstable.2 (a i) base b (coordinateFork_of_updates (R := R) a i hbase hb) hpair

end ImpDichotomy.CSP.Relations

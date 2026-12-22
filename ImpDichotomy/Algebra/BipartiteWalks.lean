import ImpDichotomy.Algebra.MinimalPaths
import ImpDichotomy.Algebra.SmoothDigraphPaths

/-!
# Signed walks lifted from bipartite paths

Forward edges go from the left carrier to the right carrier. Their signed
length telescopes to the difference between endpoint sides, so a left-to-right
path gives algebraic length one whenever its endpoint images coincide.
-/

namespace ImpDichotomy.Algebra

open SmoothDigraph

variable {D E X : Type} {k : ℕ}

def sideValue : Sum D E → ℤ
  | .inl _ => 0
  | .inr _ => 1

theorem walk_of_minimalConnected
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (H : Set (X × X)) (f : Sum D E → X)
    (hforward : ∀ (a : D) (b : E), MinimalVertex tD a → MinimalVertex tE b →
      (a, b) ∈ R → (f (.inl a), f (.inr b)) ∈ H)
    {x y : Sum D E} (hpath : MinimalConnected tD tE R x y) :
    ∃ path : List Bool, Walk H path (f x) (f y) ∧
      algebraicLength path = sideValue y - sideValue x := by
  have hstep (a b : Sum D E) (hab : MinimalEdge tD tE R a b) :
      ∃ path : List Bool, Walk H path (f a) (f b) ∧
        algebraicLength path = sideValue b - sideValue a := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact False.elim hab
      | inr b =>
        refine ⟨[true], (walk_singleton H true _ _).mpr ?_, ?_⟩
        · exact hforward a b hab.1 hab.2.1 hab.2.2
        · norm_num [algebraicLength, sideValue]
    | inr a =>
      cases b with
      | inr b => exact False.elim hab
      | inl b =>
        refine ⟨[false], (walk_singleton H false _ _).mpr ?_, ?_⟩
        · exact hforward b a hab.1 hab.2.1 hab.2.2
        · norm_num [algebraicLength, sideValue]
  have hprop (z : Sum D E) (hz : MinimalConnected tD tE R x z) :
      ∃ path : List Bool, Walk H path (f x) (f z) ∧
        algebraicLength path = sideValue z - sideValue x := by
    induction hz with
    | refl => exact ⟨[], rfl, by simp only [algebraicLength, sub_self]⟩
    | @tail a b hxa hab ih =>
      obtain ⟨p, hp, hplen⟩ := ih
      obtain ⟨q, hq, hqlen⟩ := hstep a b hab
      refine ⟨p ++ q, hp.append hq, ?_⟩
      rw [algebraicLength_append, hplen, hqlen]
      ring
  exact hprop y hpath

end ImpDichotomy.Algebra

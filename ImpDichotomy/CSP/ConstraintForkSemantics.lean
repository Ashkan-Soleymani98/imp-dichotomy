import ImpDichotomy.CSP.ExpandedCoverPaths

/-!
# Coordinate congruences determined by actual constraint predicates

For an injective scope, a coordinate fork is exactly a pair of values
realized by a global assignment and its one-variable update.  Equivalent
actual predicates therefore give the same coordinate congruence at a
common variable, independent of finite argument ordering.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m l k : ℕ}

namespace Constraint

theorem scopeTuple_update [DecidableEq X] (c : Constraint X A) [DecidableEq c.Index]
    (hinj : Function.Injective c.scope) (a : ∀ x, A x) (i : c.Index) (b : A (c.scope i)) :
    (fun j => Function.update a (c.scope i) b (c.scope j)) =
      Function.update (fun j => a (c.scope j)) i b := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self]
  · rw [Function.update_of_ne (fun h => hji (hinj h)), Function.update_of_ne hji]

/-- This predicate uses actual physical variables and is independent of
how a constraint happens to index its arguments. -/
def semanticFork [DecidableEq X] (c : Constraint X A) (x : X) : Set (A x × A x) :=
  {p | ∃ a : ∀ y, A y, a x = p.1 ∧ c.Satisfies a ∧ c.Satisfies (Function.update a x p.2)}

theorem coordinateFork_eq_semanticFork [DecidableEq X] [∀ x, Nonempty (A x)]
    (c : Constraint X A) [DecidableEq c.Index] (hinj : Function.Injective c.scope) (i : c.Index) :
    Relations.coordinateFork c.relation i = c.semanticFork (c.scope i) := by
  ext p
  constructor
  · rintro ⟨t, ht, hti, htup⟩
    obtain ⟨a, ha⟩ := c.exists_assignment_realizing hinj t
    have hlocal := funext ha
    refine ⟨a, (ha i).trans hti, ?_, ?_⟩
    · change (fun j => a (c.scope j)) ∈ c.relation
      rwa [hlocal]
    · change (fun j => Function.update a (c.scope i) p.2 (c.scope j)) ∈ c.relation
      rwa [c.scopeTuple_update hinj, hlocal]
  · rintro ⟨a, hai, ha, haup⟩
    refine ⟨fun j => a (c.scope j), ha, hai, ?_⟩
    change (fun j => Function.update a (c.scope i) p.2 (c.scope j)) ∈ c.relation at haup
    rwa [c.scopeTuple_update hinj] at haup

theorem semanticFork_eq_of_predicate_eq [DecidableEq X]
    {c d : Constraint X A} (heq : c.SemanticallyEquivalent d) (x : X) :
    c.semanticFork x = d.semanticFork x := by
  ext p
  constructor <;> rintro ⟨a, hai, ha, haup⟩
  · exact ⟨a, hai, (Eq.to_iff (congrArg (fun R => a ∈ R) heq)).mp ha,
      (Eq.to_iff (congrArg (fun R => Function.update a x p.2 ∈ R) heq)).mp haup⟩
  · exact ⟨a, hai, (Eq.to_iff (congrArg (fun R => a ∈ R) heq)).mpr ha,
      (Eq.to_iff (congrArg (fun R => Function.update a x p.2 ∈ R) heq)).mpr haup⟩

end Constraint

namespace ForkData

variable [DecidableEq X] [∀ x, Nonempty (A x)]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

theorem congruenceAt_iff_semanticFork {x : X} (p : OccurrenceAt P x)
    (hinj : Function.Injective (P.constraint p.val.constraint).scope) (a b : A x) :
    (F.congruenceAt p).setoid.r a b ↔
      (a, b) ∈ (P.constraint p.val.constraint).semanticFork x := by
  rcases p with ⟨o, ho⟩
  cases ho
  exact Eq.to_iff (congrArg (fun R => (a, b) ∈ R)
    ((P.constraint o.constraint).coordinateFork_eq_semanticFork hinj o.argument))

/-- Equality of the original predicates, not a supplied congruence equality,
is enough to identify the actual coordinate congruences. -/
theorem congruenceAt_eq_of_predicate_eq
    {Q : System X A l} [∀ j : Fin l, DecidableEq (Q.constraint j).Index] (G : ForkData Q w)
    {x : X} (p : OccurrenceAt P x) (q : OccurrenceAt Q x)
    (hinjp : Function.Injective (P.constraint p.val.constraint).scope)
    (hinjq : Function.Injective (Q.constraint q.val.constraint).scope)
    (heq : (P.constraint p.val.constraint).SemanticallyEquivalent (Q.constraint q.val.constraint)) :
    F.congruenceAt p = G.congruenceAt q := by
  apply OperationCongruence.ext
  intro a b
  rw [F.congruenceAt_iff_semanticFork p hinjp a b, G.congruenceAt_iff_semanticFork q hinjq a b,
    Constraint.semanticFork_eq_of_predicate_eq heq]

end ForkData
end ImpDichotomy.CSP.Heterogeneous

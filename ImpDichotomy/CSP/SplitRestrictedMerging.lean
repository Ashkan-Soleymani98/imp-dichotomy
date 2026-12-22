import ImpDichotomy.CSP.SplitMerging

/-!
# Restricted-domain unsatisfiability of T2 conjoined with actual Upsilon

The proved actual merge retains every restricted domain, including unused
variables.  Hence an original restricted unsatisfiable system makes its
actual split system plus the three displayed Upsilon congruence tests
unsatisfiable.  This is the first concrete contradiction in source 9.11;
no claim that the split system alone is already unsatisfiable is made.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem split_merge_restricted_solution {x : X} (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y))
    {a : ∀ y : SplitVariable.Variable x, A (SplitVariable.parent x y)}
    (ha : a ∈ (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y)))
    (z : A x) (hz : z ∈ D x)
    (hfirst : (F.congruenceAt p).setoid.r (a (.inl (0 : Fin 2))) z)
    (hsecond : (F.congruenceAt q).setoid.r (a (.inl (1 : Fin 2))) z)
    (hother : ∀ e ∈ F.splitOtherCongruences x (F.congruenceAt p) (F.congruenceAt q),
      e.setoid.r (a (.inl (1 : Fin 2))) z) :
    Function.update (SplitVariable.readAssignment x 0 a) x z ∈ P.restrictedSolutions D := by
  refine ⟨F.split_merge_solution p q hinj ha.1 z hfirst hsecond hother, ?_⟩
  intro y
  by_cases hy : y = x
  · subst y
    simpa only [Function.update_self] using hz
  · rw [Function.update_of_ne hy, SplitVariable.readAssignment_other x 0 a hy]
    exact ha.2 (.inr ⟨y, hy⟩)

/-- The extra existential value is exactly the original-variable value in
Upsilon.  All three tests are actual congruences already present in the
source T2 construction, rather than a supplied merge-correctness premise. -/
theorem split_with_upsilon_unsatisfiable {x : X} (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (hunsat : P.restrictedSolutions D = ∅) :
    ¬∃ a : ∀ y : SplitVariable.Variable x, A (SplitVariable.parent x y),
      a ∈ (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y)) ∧
      ∃ z ∈ D x,
        (F.congruenceAt p).setoid.r (a (.inl (0 : Fin 2))) z ∧
        (F.congruenceAt q).setoid.r (a (.inl (1 : Fin 2))) z ∧
        ∀ e ∈ F.splitOtherCongruences x (F.congruenceAt p) (F.congruenceAt q),
          e.setoid.r (a (.inl (1 : Fin 2))) z := by
  rintro ⟨a, ha, z, hz, hfirst, hsecond, hother⟩
  have hm := F.split_merge_restricted_solution p q hinj D ha z hz hfirst hsecond hother
  exact (Eq.to_iff (congrArg (fun R => Function.update (SplitVariable.readAssignment x 0 a) x z ∈ R)
    hunsat)).mp hm

end ImpDichotomy.CSP.Heterogeneous.ForkData

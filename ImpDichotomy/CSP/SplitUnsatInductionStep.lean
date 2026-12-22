import ImpDichotomy.CSP.SplitKeyBackground

/-!
# The concrete source9.11 step under its smaller9.9 obligations

An actual restricted T2 solution supplies the background pair.  Actual
split constraints and the proved merge discharge all premises of the
two-family contradiction.  Thus T2 itself is unsatisfiable once the
specified actual three-copy replacements satisfy the smaller9.9 induction
obligations.  Those obligations remain explicit; this is not the completed
simultaneous9.5--9.9 induction or a supplied global solver principle.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra AlgebraicReductions Relations CongruenceMerge

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]
    {x : X} [Fintype (A x)]

theorem split_nonlinear_unsatisfiable_of_threeCopyUnsat (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (B : Finset (A x)) (hD : D x = (↑B : Set (A x)))
    (hw : IsSpecialWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (hB : BinaryAbsorbs (w x) Set.univ (↑B : Set (A x)) ∨ IsCenter (w x) (↑B : Set (A x)) ∨
      (NoProperCenter (w x) ∧
        IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w x)) (↑B : Set (A x))))
    (hunsat : P.restrictedSolutions D = ∅)
    (hnadj : ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q))
    (hcopy : SelectedThreeCopyUnsat (F.congruenceAt p) (F.congruenceAt q)
      (F.splitOtherIntersection p q) B (F.splitBackground p q D B))
    (hcopy' : SelectedThreeCopyUnsat (F.congruenceAt q) (F.congruenceAt p)
      (F.splitOtherIntersection p q) B (swappedBackground (F.splitBackground p q D B))) :
    (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨b, hb⟩ := F.splitBackground_nonempty_of_solution p q D B hD ha
  obtain ⟨hfirst, hsecond⟩ := F.splitBackground_covers p q D B hb
  apply hnadj
  exact nonlinear_adjacent_of_threeCopy_unsat (F.congruenceAt p) (F.congruenceAt q)
    (F.splitOtherIntersection p q) (F.irreducibleAt p) (F.irreducibleAt q) B hw hk hB
    (F.splitBackground p q D B) b hb (fun _ ht => F.splitBackground_other p q D B ht)
    (F.splitBackground_original_disjoint p q hinj D B hD hunsat) hfirst hsecond hcopy hcopy'

theorem split_linear_unsatisfiable_of_threeCopyUnsat (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (B : Finset (A x)) (hD : D x = (↑B : Set (A x)))
    (hw : IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (hB : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (↑B : Set (A x)))
    (hunsat : P.restrictedSolutions D = ∅)
    (hnadj : ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q))
    (hcopy : SelectedThreeCopyUnsat (F.congruenceAt p) (F.congruenceAt q)
      (F.splitOtherIntersection p q) B (F.splitBackground p q D B))
    (hcopy' : SelectedThreeCopyUnsat (F.congruenceAt q) (F.congruenceAt p)
      (F.splitOtherIntersection p q) B (swappedBackground (F.splitBackground p q D B))) :
    (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨b, hb⟩ := F.splitBackground_nonempty_of_solution p q D B hD ha
  obtain ⟨hfirst, hsecond⟩ := F.splitBackground_covers p q D B hb
  apply hnadj
  exact linear_adjacent_of_threeCopy_unsat (F.congruenceAt p) (F.congruenceAt q)
    (F.splitOtherIntersection p q) (F.irreducibleAt p) (F.irreducibleAt q) B hw hk hB
    (F.splitBackground p q D B) b hb (fun _ ht => F.splitBackground_other p q D B ht)
    (F.splitBackground_original_disjoint p q hinj D B hD hunsat) hfirst hsecond hcopy hcopy'

end ImpDichotomy.CSP.Heterogeneous.ForkData

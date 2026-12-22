import ImpDichotomy.CSP.SplitAssignments
import ImpDichotomy.CSP.SplitCongruenceTables

/-!
# The actual merge step for the split-variable transformation

An actual T2 solution together with a value satisfying the three source
Upsilon congruence conditions merges into an actual original solution.
The added original-coordinate tables provide the intermediate pairs;
rectangularity supplies each verified one-coordinate update.  This proves
the first unsatisfiability step in source 9.11, while the later key-relation
and strategy induction proving T2 itself unsatisfiable is kept separate.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace OccurrenceAt

omit [DecidableEq X] [∀ j : Fin m, DecidableEq (P.constraint j).Index] [∀ x, Finite (A x)] in
theorem eq_of_constraint_eq {x : X} (p q : OccurrenceAt P x)
    (hinj : Function.Injective (P.constraint p.val.constraint).scope)
    (hconstraint : p.val.constraint = q.val.constraint) : p = q := by
  rcases p with ⟨⟨j, i⟩, hp⟩
  rcases q with ⟨⟨r, i'⟩, hq⟩
  change j = r at hconstraint
  subst r
  have hii' := hinj (hp.trans hq.symm)
  change i = i' at hii'
  subst i'
  rfl

end OccurrenceAt

namespace ForkData

omit [DecidableEq X] [∀ x, Finite (A x)] in
theorem splitSide_at_occurrence {x : X} (u : OccurrenceAt P x)
    (hinj : Function.Injective (P.constraint u.val.constraint).scope)
    (second : OperationCongruence (w x)) :
    F.splitSide x second u.val.constraint = 1 ↔ F.congruenceAt u = second := by
  rw [F.splitSide_eq_one_iff]
  constructor
  · rintro ⟨v, hconstraint, hv⟩
    have hsame : u = v := u.eq_of_constraint_eq v hinj hconstraint.symm
    exact hsame.symm ▸ hv
  · intro h
    exact ⟨u, rfl, h⟩

/-- The exact three congruence conditions of the concrete Upsilon formula
merge an actual split-system solution into the original constraint tables. -/
theorem split_merge_solution {x : X} (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    {a : ∀ y : SplitVariable.Variable x, A (SplitVariable.parent x y)}
    (ha : a ∈ (F.splitSystem p q).Solutions) (z : A x)
    (hfirst : (F.congruenceAt p).setoid.r (a (.inl (0 : Fin 2))) z)
    (hsecond : (F.congruenceAt q).setoid.r (a (.inl (1 : Fin 2))) z)
    (hother : ∀ e ∈ F.splitOtherCongruences x (F.congruenceAt p) (F.congruenceAt q),
      e.setoid.r (a (.inl (1 : Fin 2))) z) :
    Function.update (SplitVariable.readAssignment x 0 a) x z ∈ P.Solutions := by
  classical
  intro j
  have hSat := SplitVariable.original_satisfied_of_solution P x
    (F.splitSide x (F.congruenceAt q)) (F.splitTables p q) ha j
  by_cases hoccurs : x ∈ (P.constraint j).scopeVariables
  · obtain ⟨i, hi⟩ := hoccurs
    let u : OccurrenceAt P x := ⟨⟨j, i⟩, hi⟩
    by_cases hsecondEq : F.congruenceAt u = F.congruenceAt q
    · have hside : F.splitSide x (F.congruenceAt q) j = 1 :=
        (F.splitSide_at_occurrence u (hinj j) _).mpr hsecondEq
      rw [hside] at hSat
      have hfork : (F.congruenceAt u).setoid.r (SplitVariable.readAssignment x 1 a x) z := by
        rw [SplitVariable.readAssignment_selected, hsecondEq]
        exact hsecond
      have hup := F.update_at_occurrence u (hinj j) _ z hSat hfork
      rw [← SplitVariable.readAssignment_update_eq x 0 1 a z] at hup
      exact hup
    · have hside : F.splitSide x (F.congruenceAt q) j = 0 := by
        unfold splitSide
        rw [if_neg (by
          rintro ⟨v, hvj, hveq⟩
          have hsame : u = v := u.eq_of_constraint_eq v (hinj j) hvj.symm
          exact hsecondEq (hsame.symm ▸ hveq))]
      rw [hside] at hSat
      have hfork : (F.congruenceAt u).setoid.r (SplitVariable.readAssignment x 0 a x) z := by
        rw [SplitVariable.readAssignment_selected]
        by_cases hfirstEq : F.congruenceAt u = F.congruenceAt p
        · rw [hfirstEq]
          exact hfirst
        · have humem : F.congruenceAt u ∈ F.splitOtherCongruences x (F.congruenceAt p) (F.congruenceAt q) :=
            ⟨⟨u, rfl⟩, hfirstEq, hsecondEq⟩
          have hpairmem : congruencePairs (F.congruenceAt u) ∈ F.splitTables p q := by
            apply List.mem_append_right
            exact (F.mem_splitOtherPairs_iff x _ _ _).mpr ⟨_, ⟨u, rfl⟩, hfirstEq, hsecondEq, rfl⟩
          have hpair := SplitVariable.pair_mem_of_solution P x
            (F.splitSide x (F.congruenceAt q)) (F.splitTables p q) ha hpairmem
          exact (F.congruenceAt u).setoid.trans hpair (hother _ humem)
      exact F.update_at_occurrence u (hinj j) _ z hSat hfork
  · have hzero : (P.constraint j).Satisfies (SplitVariable.readAssignment x 0 a) := by
      apply ((P.constraint j).satisfies_congr_on_scope (a := SplitVariable.readAssignment x
        (F.splitSide x (F.congruenceAt q) j) a) (b := SplitVariable.readAssignment x 0 a) ?_).mp hSat
      intro i
      have hi : (P.constraint j).scope i ≠ x := fun h => hoccurs ⟨i, h⟩
      rw [SplitVariable.readAssignment_other x _ a hi, SplitVariable.readAssignment_other x _ a hi]
    exact (P.constraint j).satisfies_update_of_not_occurs _ z hoccurs hzero

end ForkData
end ImpDichotomy.CSP.Heterogeneous

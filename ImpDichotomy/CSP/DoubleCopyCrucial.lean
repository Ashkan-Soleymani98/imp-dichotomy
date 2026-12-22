import ImpDichotomy.CSP.DoubleCopyReplacement

/-!
# Actual cruciality at the first successful copied-table replacement

The solution after the first crossing satisfies every other original
constraint and every strict compatible weakening of the selected table.
Criticality and leastness come from the original `ForkData` tables and
the proved typed-renaming transport; they are not additional premises.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [indexDecidable : ∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable instance prefixSystemIndexDecidableEq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (n : ℕ)
    (j : Fin (constraints F root hk hcycle (prefixTables F root n)).length) :
    DecidableEq ((prefixSystem F root hk hcycle n).constraint j).Index := Classical.decEq _

theorem first_replacement_crucial (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (domains : ∀ x, Set (A x))
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (r : Fin (F.componentList root).length)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => domains (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun z => domains (parent F root z))).Nonempty) :
    (prefixSystem F root hk hcycle r.val).IsCrucialConstraint
      (fun z => w (parent F root z)) (fun z => domains (parent F root z))
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) := by
  classical
  refine ⟨?_, hbefore, ?_⟩
  · change @NoDummy _ _ (Classical.decEq _) _
    unfold prefixSystem
    rw [constraint_copiedPosition]
    rw [Subsingleton.elim (Classical.decEq
      (copiedConstraint F root (prefixTables F root r.val) r).Index)
      (indexDecidable ((F.componentList root).get r))]
    exact (copied_selected_critical F root r).no_dummy
  · obtain ⟨a, ha⟩ := hafter
    refine ⟨a, ⟨?_, ?_⟩, ha.2⟩
    · intro j hj
      exact before_other_satisfied_of_after F root hk hcycle r a ha.1 j hj
    · change a ∈ ((system F root hk hcycle (prefixTables F root r.val)).constraint
        (copiedPosition F root hk hcycle (prefixTables F root r.val) r)).allWeaker _
      rw [constraint_copiedPosition]
      have hscope : Function.Injective (copiedConstraint F root (prefixTables F root r.val) r).scope := by
        intro i j hij
        apply hinj ((F.componentList root).get r)
        have h := congrArg (parent F root) hij
        exact (parent_rename F root 0 _).symm.trans (h.trans (parent_rename F root 0 _))
      apply (copiedConstraint F root (prefixTables F root r.val) r).satisfies_allWeaker_of_least_cover
        (fun z => w (parent F root z)) hscope (copied_selected_cover_least F root r) a
      have hs := ha.1 (copiedPosition F root hk hcycle (prefixTables F root (r.val + 1)) r)
      unfold prefixSystem at hs
      rw [constraint_copiedPosition] at hs
      exact hs

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

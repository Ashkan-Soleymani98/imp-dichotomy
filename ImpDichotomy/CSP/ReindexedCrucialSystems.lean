import ImpDichotomy.CSP.CrucialInstances

/-! # Bijective constraint numbering preserves actual cruciality -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m l r : ℕ}

def System.reindexConstraints (P : System X A m) (e : Fin l≃Fin m) : System X A l :=
  ⟨fun j => P.constraint (e j)⟩

instance System.reindexConstraints_indexDecidableEq (P : System X A m)
    [∀ j, DecidableEq (P.constraint j).Index] (e : Fin l≃Fin m) (j : Fin l) :
    DecidableEq ((P.reindexConstraints e).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraint (e j)).Index)

theorem System.reindexConstraints_solutions (P : System X A m) (e : Fin l≃Fin m) :
    (P.reindexConstraints e).Solutions=P.Solutions := by
  ext a
  constructor
  · intro h j
    simpa only [reindexConstraints,e.apply_symm_apply] using h (e.symm j)
  · intro h j
    exact h (e j)

theorem System.reindexConstraints_restrictedSolutions (P : System X A m)
    (e : Fin l≃Fin m) (D : ∀ x, Set (A x)) :
    (P.reindexConstraints e).restrictedSolutions D=P.restrictedSolutions D := by
  ext a
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [P.reindexConstraints_solutions e]

theorem System.reindexConstraints_afterWeakening (P : System X A m) (e : Fin l≃Fin m)
    (w : ∀ x, (Fin r → A x) → A x) (selected : Fin l) :
    (P.reindexConstraints e).solutionsAfterWeakening w selected=P.solutionsAfterWeakening w (e selected) := by
  ext a
  constructor
  · rintro ⟨hrest,hweak⟩
    refine ⟨?_,hweak⟩
    intro j hj
    have hne : e.symm j≠selected := by
      intro heq
      exact hj ((e.apply_symm_apply j).symm.trans (congrArg e heq))
    simpa only [reindexConstraints,e.apply_symm_apply] using hrest (e.symm j) hne
  · rintro ⟨hrest,hweak⟩
    exact ⟨fun j hj => hrest (e j) (fun heq => hj (e.injective heq)),hweak⟩

theorem System.reindexConstraints_crucialConstraint_iff (P : System X A m)
    [∀ j, DecidableEq (P.constraint j).Index] (e : Fin l≃Fin m)
    (w : ∀ x, (Fin r → A x) → A x) (D : ∀ x, Set (A x)) (selected : Fin l) :
    (P.reindexConstraints e).IsCrucialConstraint w D selected ↔ P.IsCrucialConstraint w D (e selected) := by
  constructor
  · intro h
    refine ⟨h.no_dummy,?_,?_⟩
    · simpa only [P.reindexConstraints_restrictedSolutions e D] using h.unsatisfiable
    · simpa only [P.reindexConstraints_afterWeakening e w selected] using h.weakened_solution
  · intro h
    refine ⟨h.no_dummy,?_,?_⟩
    · simpa only [P.reindexConstraints_restrictedSolutions e D] using h.unsatisfiable
    · simpa only [P.reindexConstraints_afterWeakening e w selected] using h.weakened_solution

theorem System.reindexConstraints_crucial_iff (P : System X A m)
    [∀ j, DecidableEq (P.constraint j).Index] (e : Fin l≃Fin m)
    (w : ∀ x, (Fin r → A x) → A x) (D : ∀ x, Set (A x)) :
    (P.reindexConstraints e).IsCrucial w D ↔ P.IsCrucial w D := by
  constructor
  · intro h
    refine ⟨⟨e (Classical.choice h.nonempty)⟩,?_⟩
    intro j
    have h' := (P.reindexConstraints_crucialConstraint_iff e w D (e.symm j)).mp (h.constraint (e.symm j))
    simpa only [e.apply_symm_apply] using h'
  · intro h
    exact ⟨⟨e.symm (Classical.choice h.nonempty)⟩,
      fun j => (P.reindexConstraints_crucialConstraint_iff e w D j).mpr (h.constraint (e j))⟩

end ImpDichotomy.CSP.Heterogeneous

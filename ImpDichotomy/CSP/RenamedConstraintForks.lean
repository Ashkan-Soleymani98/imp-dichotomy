import ImpDichotomy.CSP.RenamedConstraintAlgebras

/-! # Actual subdirect rows, forks, and rectangularity of copied tables -/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X Y : Type} {A : X → Type}

theorem renamed_subdirect (c : Constraint X A)
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (hsub : IsSubdirectRelation c.relation) :
    IsSubdirectRelation (c.renameVariables parent rename hparent).relation := by
  intro i b
  let e := c.renameRowEquiv parent rename hparent
  obtain ⟨a, ha, hai⟩ := hsub i (castValue (hparent (c.scope i)) b)
  refine ⟨e.symm a, ?_, ?_⟩
  · change e (e.symm a) ∈ c.relation
    simpa only [Equiv.apply_symm_apply] using ha
  · change castValue (hparent (c.scope i)).symm (a i) = b
    rw [hai, castValue_symm_left]

theorem renamed_coordinateFork_iff (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (i : c.Index) (a b : A (parent (rename (c.scope i)))) :
    (a, b) ∈ coordinateFork (c.renameVariables parent rename hparent).relation i ↔
      (castValue (hparent (c.scope i)) a, castValue (hparent (c.scope i)) b) ∈ coordinateFork c.relation i := by
  let e := c.renameRowEquiv parent rename hparent
  constructor
  · rintro ⟨t, ht, hti, htb⟩
    refine ⟨e t, ht, congrArg (castValue (hparent (c.scope i))) hti, ?_⟩
    change e (Function.update t i b) ∈ c.relation at htb
    rwa [renameRowEquiv_update] at htb
  · rintro ⟨t, ht, hti, htb⟩
    refine ⟨e.symm t, ?_, ?_, ?_⟩
    · change e (e.symm t) ∈ c.relation
      simpa only [Equiv.apply_symm_apply] using ht
    · change castValue (hparent (c.scope i)).symm (t i) = a
      rw [hti, castValue_symm_left]
    · change e (Function.update (e.symm t) i b) ∈ c.relation
      rw [renameRowEquiv_update, Equiv.apply_symm_apply]
      exact htb

theorem renamed_rectangular (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (hrect : IsRectangular c.relation) :
    IsRectangular (c.renameVariables parent rename hparent).relation := by
  intro i a ha b hab
  let e := c.renameRowEquiv parent rename hparent
  have hfork := (c.renamed_coordinateFork_iff parent rename hparent i (a i) b).mp hab
  have hnew := hrect i (e a) ha (castValue (hparent (c.scope i)) b) hfork
  change e (Function.update a i b) ∈ c.relation
  rw [renameRowEquiv_update]
  exact hnew

end ImpDichotomy.CSP.Heterogeneous.Constraint

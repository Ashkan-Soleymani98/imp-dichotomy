import ImpDichotomy.CSP.RenamedConstraintAlgebras
import ImpDichotomy.CSP.ParallelogramExtension

/-! # Full all-partition parallelogram transport under native variable renaming -/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Relations

variable {X Y : Type} {A : X → Type}

theorem renameRowEquiv_splice (c : Constraint X A)
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x,parent (rename x)=x)
    (S : Set c.Index) [DecidablePred (fun i => i∈S)]
    (a b : ∀ i,A (parent (rename (c.scope i)))) :
    c.renameRowEquiv parent rename hparent (splice S a b)=
      splice S (c.renameRowEquiv parent rename hparent a) (c.renameRowEquiv parent rename hparent b) := by
  funext i
  by_cases hi : i∈S <;> simp [renameRowEquiv,splice,hi]

theorem renamed_parallelogram (c : Constraint X A)
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x,parent (rename x)=x)
    (hR : HasParallelogramProperty c.relation) :
    HasParallelogramProperty (c.renameVariables parent rename hparent).relation := by
  intro S _ a b hab hba hb
  let e := c.renameRowEquiv parent rename hparent
  change e a∈c.relation
  apply hR S (e a) (e b)
  · rw [←c.renameRowEquiv_splice parent rename hparent]
    exact hab
  · rw [←c.renameRowEquiv_splice parent rename hparent]
    exact hba
  · exact hb

theorem parallelogram_of_renamed (c : Constraint X A)
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x,parent (rename x)=x)
    (hR : HasParallelogramProperty (c.renameVariables parent rename hparent).relation) :
    HasParallelogramProperty c.relation := by
  let e := c.renameRowEquiv parent rename hparent
  intro S _ a b hab hba hb
  have hab' : splice S (e.symm a) (e.symm b)∈(c.renameVariables parent rename hparent).relation := by
    change e (splice S (e.symm a) (e.symm b))∈c.relation
    rw [renameRowEquiv_splice,e.apply_symm_apply,e.apply_symm_apply]
    exact hab
  have hba' : splice S (e.symm b) (e.symm a)∈(c.renameVariables parent rename hparent).relation := by
    change e (splice S (e.symm b) (e.symm a))∈c.relation
    rw [renameRowEquiv_splice,e.apply_symm_apply,e.apply_symm_apply]
    exact hba
  have hb' : e.symm b∈(c.renameVariables parent rename hparent).relation := by
    change e (e.symm b)∈c.relation
    rwa [e.apply_symm_apply]
  have h := hR S (e.symm a) (e.symm b) hab' hba' hb'
  change e (e.symm a)∈c.relation at h
  rwa [e.apply_symm_apply] at h

end ImpDichotomy.CSP.Heterogeneous.Constraint

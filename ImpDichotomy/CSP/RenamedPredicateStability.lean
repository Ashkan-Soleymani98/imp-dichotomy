import ImpDichotomy.CSP.HeterogeneousRenaming
import ImpDichotomy.CSP.NativeCoordinateStability

/-! # Physical coordinate stability under actual typed variable renaming -/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Relations

variable {X Y : Type} {A : X → Type} [DecidableEq X] [DecidableEq Y]

theorem renameAssignment_update (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x)=x) (a : ∀ y, A (parent y))
    (x : X) (z : Y) (hz : rename x=z) (ez : parent z=x) (b : A (parent z)) :
    renameAssignment parent rename hparent (Function.update a z b) =
      Function.update (renameAssignment parent rename hparent a) x (castValue ez b) := by
  subst z
  funext y
  by_cases hy : y=x
  · subst y
    simp only [renameAssignment,Function.update_self]
  · have hrename : rename y ≠ rename x :=
      fun h => hy ((Function.LeftInverse.injective hparent) h)
    simp only [renameAssignment,Function.update_of_ne hrename,Function.update_of_ne hy]

theorem renamed_predicate_stableAt (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x)=x) (x : X) (σ : Set (A x × A x))
    (hc : StableAt c.predicate x σ) (z : Y) (hz : rename x=z) (ez : parent z=x) :
    StableAt (c.renameVariables parent rename hparent).predicate z
      {p | (castValue ez p.1,castValue ez p.2) ∈ σ} := by
  intro a ha b hab
  change c.Satisfies (renameAssignment parent rename hparent (Function.update a z b))
  rw [renameAssignment_update parent rename hparent a x z hz ez b]
  have heq : renameAssignment parent rename hparent a x = castValue ez (a z) := by
    subst z
    rfl
  exact hc _ ha _ (heq.symm ▸ hab)

theorem predicate_stableAt_of_avoids (c : Constraint X A) (x : X) (σ : Set (A x × A x))
    (havoid : ∀ i, c.scope i ≠ x) : StableAt c.predicate x σ := by
  intro a ha b _
  change (fun i => Function.update a x b (c.scope i)) ∈ c.relation
  have heq : (fun i => Function.update a x b (c.scope i)) = fun i => a (c.scope i) :=
    funext (fun i => Function.update_of_ne (havoid i) _ _)
  rwa [heq]

end ImpDichotomy.CSP.Heterogeneous.Constraint

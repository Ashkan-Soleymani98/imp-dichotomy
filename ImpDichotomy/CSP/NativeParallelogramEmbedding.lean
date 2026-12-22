import ImpDichotomy.CSP.NativeEmbeddedConstraints
import ImpDichotomy.CSP.NativeParallelogramMixedDomains

/-! # Exact native-table embeddings into the surrounding three-copy system -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X : Type} {A : X → Type} [DecidableEq X]

def embeddingEquiv (free : Finset X) (z : Variable free) :
    A (parent free z) ≃ A (mixedParent free (replacementEmbedding free z)) where
  toFun := castValue (mixedParent_embedding free z).symm
  invFun := castValue (mixedParent_embedding free z)
  left_inv := castValue_symm_right _
  right_inv := castValue_symm_left _

theorem embeddingEquiv_domains (free : Finset X) (E : ∀ y,Set (A (mixedParent free y))) :
    (fun z => (embeddingEquiv free z) ⁻¹' E (replacementEmbedding free z))=replacementDomains free E := by
  funext z
  rcases z with x | (x | ⟨r,x⟩) <;> rfl

theorem embedded_renamed_constraint (c : Constraint X A) (free : Finset X)
    (rename : X → Variable free) (hparent : ∀ x,parent free (rename x)=x) :
    (c.renameVariables (parent free) rename hparent).mapVariables
        (replacementEmbedding free) (embeddingEquiv free)=
      c.renameVariables (mixedParent free) (fun x => replacementEmbedding free (rename x))
        (fun x => (mixedParent_embedding free (rename x)).trans (hparent x)) := by
  cases c with
  | mk Index enumeration scope relation =>
    apply congrArg (fun R : Set (∀ i : Index,A (mixedParent free (replacementEmbedding free (rename (scope i))))) =>
      (⟨Index,enumeration,(fun i => replacementEmbedding free (rename (scope i))),R⟩ :
        Constraint (MixedVariable free) (fun y => A (mixedParent free y))))
    ext t
    change (fun i => castValue (hparent (scope i))
      (castValue (mixedParent_embedding free (rename (scope i))) (t i)))∈relation ↔
        (fun i => castValue ((mixedParent_embedding free (rename (scope i))).trans
          (hparent (scope i))) (t i))∈relation
    have heq : (fun i => castValue (hparent (scope i))
        (castValue (mixedParent_embedding free (rename (scope i))) (t i)))=
        (fun i => castValue ((mixedParent_embedding free (rename (scope i))).trans
          (hparent (scope i))) (t i)) := by
      funext i
      exact (castValue_trans _ _ _).symm
    rw [heq]

theorem embedded_body_constraint (c : Constraint X A) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)] (r : Fin 3) :
    (c.renameVariables (parent free) (copyName free S r) (parent_copyName free S r)).mapVariables
      (replacementEmbedding free) (embeddingEquiv free)=
      c.renameVariables (mixedParent free) (mixedCopyName free S r) (mixedParent_copyName free S r) :=
  embedded_renamed_constraint c free _ _

private theorem rename_eq_of_scope_eq {Y : Type} (c : Constraint X A) (p : Y → X)
    (f g : X → Y) (hf : ∀ x,p (f x)=x) (hg : ∀ x,p (g x)=x)
    (hscope : ∀ i,f (c.scope i)=g (c.scope i)) :
    c.renameVariables p f hf=c.renameVariables p g hg := by
  let build (s : c.Index → Y) (hs : ∀ i,p (s i)=c.scope i) : Constraint Y (fun y => A (p y)) := {
    Index := c.Index
    enumeration := c.enumeration
    scope := s
    relation := {t | (fun i => castValue (hs i) (t i))∈c.relation} }
  have hbuild (s t : c.Index → Y) (hs : ∀ i,p (s i)=c.scope i)
      (ht : ∀ i,p (t i)=c.scope i) (heq : s=t) : build s hs=build t ht := by
    cases heq
    rfl
  exact hbuild _ _ (fun i => hf (c.scope i)) (fun i => hg (c.scope i)) (funext hscope)

theorem embedded_background_constraint (c : Constraint X A) (free : Finset X)
    (hfree : ∀ i,c.scope i∈free) :
    (c.renameVariables (parent free) (backgroundName free) (parent_backgroundName free)).mapVariables
      (replacementEmbedding free) (embeddingEquiv free)=
      c.renameVariables (mixedParent free) Sum.inl (fun _ => rfl) := by
  rw [embedded_renamed_constraint]
  apply rename_eq_of_scope_eq
  intro i
  unfold backgroundName
  rw [dif_pos (hfree i)]
  rfl

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

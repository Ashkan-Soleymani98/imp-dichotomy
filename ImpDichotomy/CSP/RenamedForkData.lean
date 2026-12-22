import ImpDichotomy.CSP.RenamedConstraintForks
import ImpDichotomy.CSP.NativeVariableEquivalences
import ImpDichotomy.Algebra.HomomorphismKernels

/-!
# Actual fork-data transport in both directions under variable numbering

The actual row renaming is a bijective operation homomorphism. Its
checked inverse transports meet-irreducibility back, while explicit row
updates transport no-dummy and rectangularity witnesses. Thus finite
numbering can be used to obtain actual fork data for the original local
T2/T3 variable type without adding a classification premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

instance System.renameVariables_indexDecidableEq {X Y : Type} {A : X → Type} {m : ℕ}
    (P : System X A m) [∀ j,DecidableEq (P.constraint j).Index] (e : X≃Y) (j : Fin m) :
    DecidableEq ((P.renameVariables e).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraint j).Index)

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X Y : Type} {A : X → Type} {k : ℕ}

theorem isCritical_of_renamed (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x,parent (rename x)=x)
    (w : ∀ x,(Fin k → A x) → A x)
    (hR : IsCritical (fun i => w (parent ((c.renameVariables parent rename hparent).scope i)))
      (c.renameVariables parent rename hparent).relation) :
    IsCritical (fun i => w (c.scope i)) c.relation := by
  let f := c.renameRowHom parent rename hparent w
  have hf : Function.Bijective f := (c.renameRowEquiv parent rename hparent).bijective
  let g := f.inverseOfBijective hf
  have hg : Function.Bijective g := by
    refine ⟨?_,f.inverseOfBijective_surjective hf⟩
    intro a b hab
    have h := congrArg f hab
    simpa only [g,f.apply_inverseOfBijective] using h
  have hmeet := hR.meet_irreducible.preimage_of_bijective g hg
  have heq : g ⁻¹' (c.renameVariables parent rename hparent).relation=c.relation := by
    ext a
    change f (g a)∈c.relation ↔ a∈c.relation
    rw [f.apply_inverseOfBijective]
  refine ⟨heq ▸ hmeet,?_⟩
  intro i
  obtain ⟨a,ha,b,hb⟩ := hR.no_dummy i
  let e := c.renameRowEquiv parent rename hparent
  refine ⟨e a,ha,castValue (hparent (c.scope i)) b,?_⟩
  change e (Function.update a i b)∈c.relation at hb
  rwa [c.renameRowEquiv_update] at hb

theorem subdirect_of_renamed (c : Constraint X A)
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x,parent (rename x)=x)
    (hR : IsSubdirectRelation (c.renameVariables parent rename hparent).relation) :
    IsSubdirectRelation c.relation := by
  intro i b
  obtain ⟨a,ha,hai⟩ := hR i (castValue (hparent (c.scope i)).symm b)
  refine ⟨c.renameRowEquiv parent rename hparent a,ha,?_⟩
  change castValue (hparent (c.scope i)) (a i)=b
  rw [hai,castValue_symm_right]

theorem rectangular_of_renamed (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x,parent (rename x)=x)
    (hR : IsRectangular (c.renameVariables parent rename hparent).relation) :
    IsRectangular c.relation := by
  intro i a ha b hab
  let e := c.renameRowEquiv parent rename hparent
  have haNew : e.symm a∈(c.renameVariables parent rename hparent).relation := by
    change e (e.symm a)∈c.relation
    rwa [e.apply_symm_apply]
  have hfork : ((e.symm a) i,castValue (hparent (c.scope i)).symm b)∈
      coordinateFork (c.renameVariables parent rename hparent).relation i := by
    apply (c.renamed_coordinateFork_iff parent rename hparent i _ _).mpr
    simpa only [e,renameRowEquiv,Equiv.coe_fn_symm_mk,castValue_symm_right] using hab
  have hnew := hR i (e.symm a) haNew (castValue (hparent (c.scope i)).symm b) hfork
  change e (Function.update (e.symm a) i (castValue (hparent (c.scope i)).symm b))∈c.relation at hnew
  rwa [c.renameRowEquiv_update,e.apply_symm_apply,castValue_symm_right] at hnew

end ImpDichotomy.CSP.Heterogeneous.Constraint

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

variable {X Y : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x}

theorem renameVariables (F : ForkData P w) (e : X≃Y) :
    ForkData (P.renameVariables e) (fun y => w (e.symm y)) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (P.constraint j).renamed_isCritical e.symm e e.symm_apply_apply w (F.critical j)
  · intro j
    exact (P.constraint j).renamed_subdirect e.symm e e.symm_apply_apply (F.subdirect j)
  · intro j
    exact (P.constraint j).renamed_rectangular e.symm e e.symm_apply_apply (F.rectangular j)

theorem of_renameVariables (e : X≃Y)
    (G : ForkData (P.renameVariables e) (fun y => w (e.symm y))) : ForkData P w := by
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (P.constraint j).isCritical_of_renamed e.symm e e.symm_apply_apply w (G.critical j)
  · intro j
    exact (P.constraint j).subdirect_of_renamed e.symm e e.symm_apply_apply (G.subdirect j)
  · intro j
    exact (P.constraint j).rectangular_of_renamed e.symm e e.symm_apply_apply (G.rectangular j)

end ImpDichotomy.CSP.Heterogeneous.ForkData

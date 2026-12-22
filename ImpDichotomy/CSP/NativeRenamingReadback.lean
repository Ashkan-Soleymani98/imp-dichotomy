import ImpDichotomy.CSP.NativeNonlinearPreservation
import ImpDichotomy.CSP.NativeEmbeddedReadback
import ImpDichotomy.CSP.StrategyInitialIdentities

/-! # Actual current-domain support readback from a finite native numbering

Every support tuple is transported by the literal equality of its carrier
variable. Repeated scope positions retain their actual coherence; no
renaming-correctness premise or solution witness is needed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra ScopedInstance

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {m : ℕ} {A : X → Finset D}

theorem Constraint.renameVariables_domainSupports_readback
    (c : Constraint X (fun x => (A x : Set D))) (e : X≃Y) (B : Y → Finset D)
    (h : (c.renameVariables e.symm e e.symm_apply_apply).HasDomainSupports
      (fun y => {a : (A (e.symm y) : Set D) | a.val∈B y})) :
    c.HasDomainSupports (fun x => {a : (A x : Set D) | a.val∈B (e x)}) := by
  intro i a ha
  let a' : (A (e.symm (e (c.scope i))) : Set D) :=
    castValue (A := fun x => (A x : Set D)) (e.symm_apply_apply (c.scope i)).symm a
  have ha' : a'.val∈B (e (c.scope i)) := by
    simpa only [a',castValue_subtype_val] using ha
  obtain ⟨t,ht,hcoh,htD,hti⟩ := h i a' ha'
  let u : ∀ q,(A (c.scope q) : Set D) :=
    fun q => castValue (A := fun x => (A x : Set D)) (e.symm_apply_apply (c.scope q)) (t q)
  refine ⟨u,ht,?_,?_,?_⟩
  · intro q q' hqq
    apply Subtype.ext
    have hval := congrArg Subtype.val (hcoh q q' (congrArg e hqq))
    change (castValue (A := fun y => (A (e.symm y) : Set D)) (congrArg e hqq) (t q)).val=(t q').val at hval
    rw [castValue_subtype_val (A := fun y => A (e.symm y)) (congrArg e hqq) (t q)] at hval
    simpa only [u,castValue_subtype_val] using hval
  · intro q
    have hq : (t q).val∈B (e (c.scope q)) := htD q
    change (u q).val∈B (e (c.scope q))
    simpa only [u,castValue_subtype_val] using hq
  · change castValue (A := fun x => (A x : Set D)) (e.symm_apply_apply (c.scope i)) (t i)=a
    rw [hti]
    exact castValue_symm_right _ _

theorem System.toScoped_rename_withDomains_oneConsistent_readback
    (P : System X (fun x => (A x : Set D)) m) (e : X≃Y) (B : Y → Finset D)
    (hBA : ∀ y,B y⊆A (e.symm y))
    (hone : ((P.renameVariables e).toScoped.withDomains B).IsOneConsistent) :
    (P.toScoped.withDomains (B ∘ e)).IsOneConsistent := by
  have hraw := (P.renameVariables e).oneConsistentOn_of_toScoped_withDomains B hone
  apply P.toScoped_withDomains_oneConsistent (B ∘ e) (fun x => by simpa using hBA (e x))
  intro j
  exact (P.constraint j).renameVariables_domainSupports_readback e B (hraw j)

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra Heterogeneous

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r m : ℕ} {w : (Fin r → D) → D}
    {A : X → Finset D} {P : System X (fun x => (A x : Set D)) m}

theorem nativeRenameStrategy_stage_comap (S : ReductionStrategy P.toScoped w)
    (e : X≃Y) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (i : Fin (S.length+1)) : ((S.nativeRenameStrategy e hinj).stages i).comap e=S.stages i := by
  apply ClosedDomains.eq_of_domains_eq
  funext x
  change (S.stages i).domains (e.symm (e x))=(S.stages i).domains x
  rw [e.symm_apply_apply]

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

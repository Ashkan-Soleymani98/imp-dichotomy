import ImpDichotomy.CSP.RenamedForkData
import ImpDichotomy.CSP.CongruenceCharacteristics
import ImpDichotomy.CSP.ConstraintForkSemantics
import ImpDichotomy.CSP.CoverVariableNames

/-!
# Exact characteristic and persistent-name invariance under numbering

The actual dependent assignment equivalence commutes with one-coordinate
updates. Hence semantic forks, the sets of actual coordinate congruences,
and both characteristic families agree at corresponding physical names.
The finite persistent names are reindexed by the same equivalence, so
canonical finite numbering creates no births in the cover trace.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X Y : Type} {A : X → Type} [DecidableEq X] [DecidableEq Y]

theorem semanticFork_renamed_equiv (c : Constraint X A) (e : X≃Y) (y : Y) :
    (c.renameVariables e.symm e e.symm_apply_apply).semanticFork y=c.semanticFork (e.symm y) := by
  let E := Equiv.piCongrLeft' A e
  have reflect (a : ∀ y,A (e.symm y))
      (ha : (c.renameVariables e.symm e e.symm_apply_apply).Satisfies a) :
      c.Satisfies (E.symm a) := by
    apply (c.renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply (E.symm a)).mp
    change (c.renameVariables e.symm e e.symm_apply_apply).Satisfies (E (E.symm a))
    simpa only [E.apply_symm_apply] using ha
  apply Set.Subset.antisymm
  · rintro ⟨a,b⟩ ⟨s,hsy,hs,hup⟩
    refine ⟨E.symm s,?_,reflect s hs,?_⟩
    · have hval : (E.symm s) (e.symm y)=s y := congrFun (E.apply_symm_apply s) y
      exact hval.trans hsy
    · have h := reflect (Function.update s y b) hup
      change c.Satisfies ((Equiv.piCongrLeft' A e).symm (Function.update s y b)) at h
      rwa [Function.piCongrLeft'_symm_update] at h
  · rintro ⟨a,b⟩ ⟨s,hsy,hs,hup⟩
    refine ⟨E s,hsy,?_,?_⟩
    · exact (c.renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply s).mpr hs
    · change (c.renameVariables e.symm e e.symm_apply_apply).Satisfies
        (Function.update ((Equiv.piCongrLeft' A e) s) y b)
      rw [←Function.piCongrLeft'_update]
      exact (c.renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply _).mpr hup

end ImpDichotomy.CSP.Heterogeneous.Constraint

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra

variable {X Y : Type} {A : X → Type} {m k : ℕ} [DecidableEq X] [DecidableEq Y]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) (e : X≃Y)
  (G : ForkData (P.renameVariables e) (fun y => w (e.symm y)))

theorem renamed_coordinateCongruences_eq
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (y : Y) :
    G.coordinateCongruences y=F.coordinateCongruences (e.symm y) := by
  have hinjG := P.renameVariables_scope_injective e hinj
  ext c
  constructor
  · rintro ⟨u,rfl⟩
    have hi : (P.constraint u.val.constraint).scope u.val.argument=e.symm y := by
      have hu := u.property
      change e ((P.constraint u.val.constraint).scope u.val.argument)=y at hu
      simpa only [e.symm_apply_apply] using congrArg e.symm hu
    let p : OccurrenceAt P (e.symm y) := ⟨⟨u.val.constraint,u.val.argument⟩,hi⟩
    refine ⟨p,?_⟩
    apply OperationCongruence.ext
    intro a b
    rw [F.congruenceAt_iff_semanticFork p (hinj _),G.congruenceAt_iff_semanticFork u (hinjG _)]
    change (a,b)∈(P.constraint u.val.constraint).semanticFork (e.symm y) ↔
      (a,b)∈((P.constraint u.val.constraint).renameVariables e.symm e e.symm_apply_apply).semanticFork y
    rw [Constraint.semanticFork_renamed_equiv]
  · rintro ⟨p,rfl⟩
    have hi : ((P.renameVariables e).constraint p.val.constraint).scope p.val.argument=y := by
      change e ((P.constraint p.val.constraint).scope p.val.argument)=y
      have hp := p.property
      change (P.constraint p.val.constraint).scope p.val.argument=e.symm y at hp
      rw [hp,e.apply_symm_apply]
    let u : OccurrenceAt (P.renameVariables e) y := ⟨⟨p.val.constraint,p.val.argument⟩,hi⟩
    refine ⟨u,?_⟩
    apply OperationCongruence.ext
    intro a b
    rw [G.congruenceAt_iff_semanticFork u (hinjG _),F.congruenceAt_iff_semanticFork p (hinj _)]
    change (a,b)∈((P.constraint p.val.constraint).renameVariables e.symm e e.symm_apply_apply).semanticFork y ↔
      (a,b)∈(P.constraint p.val.constraint).semanticFork (e.symm y)
    rw [Constraint.semanticFork_renamed_equiv]

theorem renamed_characteristic_eq
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (y : Y) :
    G.characteristic y=F.characteristic (e.symm y) := by
  have hsets := F.renamed_coordinateCongruences_eq e G hinj y
  simp only [characteristic,firstCharacteristic,secondCharacteristic,nonAdjacentCandidates,hsets]

end ImpDichotomy.CSP.Heterogeneous.ForkData

namespace ImpDichotomy.CSP.Heterogeneous.FiniteVariableNames

variable {X Y : Type}

def reindex (N : FiniteVariableNames X) (e : X≃Y) : FiniteVariableNames Y where
  name := fun y => N.name (e.symm y)
  injective := fun _ _ h => e.symm.injective (N.injective h)
  bound := N.bound
  lt_bound := fun y => N.lt_bound (e.symm y)

@[simp] theorem reindex_name (N : FiniteVariableNames X) (e : X≃Y) (x : X) :
    (N.reindex e).name (e x)=N.name x := by simp only [reindex,e.symm_apply_apply]

end ImpDichotomy.CSP.Heterogeneous.FiniteVariableNames

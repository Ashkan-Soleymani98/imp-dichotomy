import ImpDichotomy.CSP.NumberedExpandedCovers
import ImpDichotomy.CSP.RenamedConstraintAlgebras

/-! # Actual cruciality under bijective variable renumbering

Every compatible strict weakening of a renamed constraint is pushed
through the inverse equivalence to an actual compatible strict weakening
of its original constraint. The old weakening solution therefore gives
the new one. Literal finite argument indices and no-dummy witnesses are
retained, and restricted unsatisfiability is proved on actual assignments.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {m r : ℕ}

theorem Constraint.weakerThan_original_of_renamed
    (c : Constraint X A) (e : X≃Y)
    (d : Constraint Y (fun y => A (e.symm y)))
    (hweak : d.WeakerThan (c.renameVariables e.symm e e.symm_apply_apply)) :
    (d.pushForward e.symm).WeakerThan c := by
  let E := Equiv.piCongrLeft' A e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro x ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hweak.1.1 ⟨i,rfl⟩
    refine ⟨j,?_⟩
    exact (e.symm_apply_apply _).symm.trans (congrArg e.symm hj)
  · intro a ha
    have hc := (c.renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply a).mpr ha
    exact hweak.1.2 (show (fun y => a (e.symm y))∈
      (c.renameVariables e.symm e e.symm_apply_apply).predicate from hc)
  · intro hreverse
    apply hweak.2
    intro b hb
    have hdb : (d.pushForward e.symm).Satisfies (E.symm b) := by
      change d.Satisfies (E (E.symm b))
      simpa only [E.apply_symm_apply] using hb
    have hc := (c.renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply (E.symm b)).mpr (hreverse hdb)
    change (c.renameVariables e.symm e e.symm_apply_apply).Satisfies (E (E.symm b)) at hc
    simpa only [E.apply_symm_apply] using hc

theorem System.renameVariables_restrictedSolutions_nonempty_iff
    (P : System X A m) (e : X≃Y) (D : ∀ x,Set (A x)) :
    ((P.renameVariables e).restrictedSolutions (fun y => D (e.symm y))).Nonempty ↔
      (P.restrictedSolutions D).Nonempty := by
  let E := Equiv.piCongrLeft' A e
  constructor
  · rintro ⟨b,hb,hbD⟩
    have hb' : E (E.symm b)∈(P.renameVariables e).Solutions := by simpa only [E.apply_symm_apply] using hb
    have ha := (P.renameVariables_pullback_solution_iff e (E.symm b)).mp hb'
    refine ⟨E.symm b,ha,?_⟩
    intro x
    have h := hbD (e x)
    rw [← congrFun (E.apply_symm_apply b) (e x)] at h
    change (E.symm b) (e.symm (e x))∈D (e.symm (e x)) at h
    exact Eq.mp (congrArg (fun z : X => (E.symm b) z∈D z) (e.symm_apply_apply x)) h
  · rintro ⟨a,ha,haD⟩
    exact ⟨E a,(P.renameVariables_pullback_solution_iff e a).mpr ha,fun y => haD (e.symm y)⟩

theorem System.renameVariables_restrictedSolutions_empty_iff
    (P : System X A m) (e : X≃Y) (D : ∀ x,Set (A x)) :
    (P.renameVariables e).restrictedSolutions (fun y => D (e.symm y))=∅ ↔ P.restrictedSolutions D=∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,← Set.not_nonempty_iff_eq_empty]
  exact not_congr (P.renameVariables_restrictedSolutions_nonempty_iff e D)

theorem System.IsCrucialConstraint.renameVariables
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → A x) → A x} {D : ∀ x,Set (A x)} {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected) (e : X≃Y) :
    (P.renameVariables e).IsCrucialConstraint (fun y => w (e.symm y)) (fun y => D (e.symm y)) selected := by
  let E := Equiv.piCongrLeft' A e
  refine ⟨(P.constraint selected).renamed_noDummy e.symm e e.symm_apply_apply hcr.no_dummy,
    (P.renameVariables_restrictedSolutions_empty_iff e D).mpr hcr.unsatisfiable,?_⟩
  obtain ⟨a,ha,haD⟩ := hcr.weakened_solution
  refine ⟨E a,⟨?_,?_⟩,fun y => haD (e.symm y)⟩
  · intro j hj
    exact ((P.constraint j).renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply a).mpr (ha.1 j hj)
  · intro d hd hweak
    have hweak' := (P.constraint selected).weakerThan_original_of_renamed e d hweak
    have hd' : (d.pushForward e.symm).Compatible w :=
      d.pushForward_compatible e.symm w hd
    exact ha.2 (d.pushForward e.symm) hd' hweak'

theorem System.IsCrucial.renameVariables
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → A x) → A x} {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) (e : X≃Y) :
    (P.renameVariables e).IsCrucial (fun y => w (e.symm y)) (fun y => D (e.symm y)) :=
  ⟨hcr.nonempty,fun j => (hcr.constraint j).renameVariables e⟩

instance normalizedExpandedCover_numbered_indexDecidableEq
    {P : System X A m} {w : ∀ x,(Fin r → A x) → A x}
    (C : NormalizedExpandedCover P w) (j : Fin C.count) :
    DecidableEq (C.numberedSystem.constraint j).Index :=
  inferInstanceAs (DecidableEq (C.system.constraint j).Index)

theorem NormalizedExpandedCover.numbered_crucial
    {P : System X A m} {w : ∀ x,(Fin r → A x) → A x}
    (C : NormalizedExpandedCover P w) (D : ∀ x,Set (A x))
    (hcr : C.system.IsCrucial (fun y => w (C.parent y)) (fun y => D (C.parent y))) :
    C.numberedSystem.IsCrucial (fun y => w (C.numberedParent y)) (fun y => D (C.numberedParent y)) :=
  hcr.renameVariables C.variableNumbering

end ImpDichotomy.CSP.Heterogeneous

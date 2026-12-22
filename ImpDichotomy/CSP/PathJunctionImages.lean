import ImpDichotomy.CSP.MinimalCycleConsistency
import ImpDichotomy.CSP.ConstraintPathRelations

/-!
# Full original solution images at copied path junctions

A value at an internal junction is realized by rotating the original
closed path to start there. The tuple witnesses then give an actual row
in the copied path presentation. No full projection at a dangling
argument is asserted.
-/

namespace ImpDichotomy.CSP

open Algebra ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D}

noncomputable def ConstraintPath.junctions (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)
    {x y : X} (path : ConstraintPath P x y) :
    Set (path.assignmentPresentation A.domains hw A.closed).Index := by
  induction path with
  | nil x => exact Set.univ
  | cons link rest tail =>
    exact {i | match i with
      | .inl j => j=link.first ∨ j=link.last
      | .inr j => j∈tail}

omit [DecidableEq X] [DecidableEq D] in
theorem ConstraintPath.first_mem_junctions (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)
    {x y : X} (path : ConstraintPath P x y) :
    (path.assignmentPresentation A.domains hw A.closed).first ∈ path.junctions A hw := by
  classical
  cases path <;> simp [ConstraintPath.junctions,ConstraintPath.assignmentPresentation]

omit [DecidableEq X] [DecidableEq D] in
theorem ConstraintPath.last_mem_junctions (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)
    {x y : X} (path : ConstraintPath P x y) :
    (path.assignmentPresentation A.domains hw A.closed).last ∈ path.junctions A hw := by
  induction path with
  | nil x => trivial
  | cons link rest ih => exact ih

theorem ConstraintPath.junction_complement_witness
    (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)
    (hcycle : IsCycleConsistent P A.domains) {x y : X} (path : ConstraintPath P x y)
    (closing : ConstraintPath P y x)
    (i : (path.assignmentPresentation A.domains hw A.closed).Index)
    (hi : i ∈ path.junctions A hw) (a : D)
    (ha : a ∈ A.domains ((path.assignmentPresentation A.domains hw A.closed).parent i)) :
    ∃ row ∈ (path.assignmentPresentation A.domains hw A.closed).rows,row i=a ∧
      closing.Supports A.domains
        (row (path.assignmentPresentation A.domains hw A.closed).last)
        (row (path.assignmentPresentation A.domains hw A.closed).first) := by
  classical
  induction path with
  | nil x =>
    cases i
    exact ⟨fun _ => a,ha,rfl,hcycle.2 x a ha closing⟩
  | @cons x z y link rest ih =>
    let T := rest.assignmentPresentation A.domains hw A.closed
    let S := (ConstraintPath.cons link rest).assignmentPresentation A.domains hw A.closed
    let step : ConstraintPath P x z := .cons link (.nil z)
    have extend (tail : T.Index → D) (htail : tail ∈ T.rows)
        (hcomp : (closing.append step).Supports A.domains (tail T.last) (tail T.first)) :
        ∃ row ∈ S.rows,(∀ j,row (.inr j)=tail j) ∧ row (.inl link.last)=tail T.first ∧
          closing.Supports A.domains (row S.last) (row S.first) := by
      obtain ⟨c,hclose,hstep⟩ := (closing.supports_append_iff step _ _).mp hcomp
      obtain ⟨d,⟨u,hu,hadm,hfirst,hlast⟩,hd,_⟩ := hstep
      refine ⟨Sum.elim u tail,⟨hu,hadm,htail,hlast.trans hd⟩,fun _ => rfl,hlast.trans hd,?_⟩
      change closing.Supports A.domains (tail T.last) (u link.first)
      rwa [hfirst]
    cases i with
    | inl j =>
      have hj : j=link.first ∨ j=link.last := by
        exact hi
      rcases hj with rfl | rfl
      · have ha' : a ∈ A.domains x := by
          change a ∈ A.domains (link.constraint.scope link.first) at ha
          rwa [link.first_scope] at ha
        have hs := hcycle.2 x a ha' ((ConstraintPath.cons link rest).append closing)
        obtain ⟨b,hpath,hclose⟩ := ((ConstraintPath.cons link rest).supports_append_iff closing a a).mp hs
        obtain ⟨row,hrow,_,hfirst,hlast⟩ :=
          (S.supports_iff A.domains (fun _ => Finset.Subset.refl _) a b).mp hpath
        refine ⟨row,hrow,hfirst,?_⟩
        change closing.Supports A.domains (row S.last) (row S.first)
        rw [hfirst,hlast]
        exact hclose
      · have ha' : a ∈ A.domains (T.parent T.first) := by
          change a ∈ A.domains (link.constraint.scope link.last) at ha
          rw [T.first_scope]
          rwa [link.last_scope] at ha
        obtain ⟨tail,htail,hvalue,hcomp⟩ := ih (closing.append step) T.first
          (rest.first_mem_junctions A hw) ha'
        obtain ⟨row,hrow,_,hlast,hclose⟩ := extend tail htail hcomp
        exact ⟨row,hrow,hlast.trans hvalue,hclose⟩
    | inr j =>
      have hj : j ∈ rest.junctions A hw := by
        exact hi
      obtain ⟨tail,htail,hvalue,hcomp⟩ := ih (closing.append step) j hj ha
      obtain ⟨row,hrow,hvalues,_,hclose⟩ := extend tail htail hcomp
      exact ⟨row,hrow,(hvalues j).trans hvalue,hclose⟩

theorem ConstraintPath.junction_loopRows_onto
    (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)
    (hcycle : IsCycleConsistent P A.domains) {x : X} (path : ConstraintPath P x x)
    (i : (path.assignmentPresentation A.domains hw A.closed).Index)
    (hi : i ∈ path.junctions A hw) (a : D)
    (ha : a ∈ A.domains ((path.assignmentPresentation A.domains hw A.closed).parent i)) :
    ∃ row ∈ (path.assignmentPresentation A.domains hw A.closed).loopRows,row i=a := by
  obtain ⟨row,hrow,hvalue,hclose⟩ := path.junction_complement_witness A hw hcycle (.nil x) i hi a ha
  exact ⟨row,⟨hrow,hclose.1.symm⟩,hvalue⟩

end ImpDichotomy.CSP

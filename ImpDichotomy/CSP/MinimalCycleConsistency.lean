import ImpDichotomy.CSP.PathAssignmentPresentations
import ImpDichotomy.CSP.MinimalDomainProjections
import ImpDichotomy.CSP.CopiedReductions

/-!
# Satisfiable minimal reductions preserve actual path cycle consistency

Fresh finite argument copies realize each path. Identifying its two
endpoints gives a compatible relation with full original root projection.
An actual reduced solution witnesses nonemptiness of its restriction.
Minimal absorbing, central or linear projection then retains every reduced
root value. No global subdirectness of the original solution relation is
assumed. The PC branch and irreducibility are separate obligations.
-/

namespace ImpDichotomy.CSP

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D}

namespace ConstraintPath.AssignmentPresentation

variable {A : Domains X D} {x : X} {path : ConstraintPath P x x}

def loopRows (T : path.AssignmentPresentation A w) : Set (T.Index → D) :=
  {row | row ∈ T.rows ∧ row T.first=row T.last}

omit [DecidableEq X] [DecidableEq D] in
theorem loopRows_closed (T : path.AssignmentPresentation A w) :
    IsSubuniverse (powerOperation w) T.loopRows := by
  intro args hargs
  exact ⟨T.closed args (fun j => (hargs j).1),congrArg w (funext (fun j => (hargs j).2))⟩

omit [DecidableEq X] [DecidableEq D] in
theorem loopRows_onto (T : path.AssignmentPresentation A w)
    (hcycle : IsCycleConsistent P A) (a : D) (ha : a ∈ A (T.parent T.first)) :
    ∃ row ∈ T.loopRows,row T.first=a := by
  have ha' : a ∈ A x := by simpa only [T.first_scope] using ha
  obtain ⟨row,hrow,_,hfirst,hlast⟩ :=
    (T.supports_iff A (fun _ => Finset.Subset.refl _) a a).mp (hcycle.2 x a ha' path)
  exact ⟨row,⟨hrow,hfirst.trans hlast.symm⟩,hfirst⟩

omit [DecidableEq X] [DecidableEq D] in
theorem loopRows_restriction_nonempty (T : path.AssignmentPresentation A w)
    (B : Domains X D) (hBA : ∀ z,B z ⊆ A z)
    (hsol : ∃ φ ∈ P.Solutions,Respects B φ) :
    ∃ row ∈ T.loopRows,∀ i,row i ∈ B (T.parent i) := by
  classical
  obtain ⟨φ,hφ,hB⟩ := hsol
  obtain ⟨row,hrow,hrowB,hfirst,hlast⟩ :=
    (T.supports_iff B hBA (φ x) (φ x)).mp (path.supports_of_solution hφ hB)
  exact ⟨row,⟨hrow,hfirst.trans hlast.symm⟩,hrowB⟩

omit [DecidableEq X] [DecidableEq D] in
theorem supports_of_full_loop_projection (T : path.AssignmentPresentation A w)
    (B : Domains X D) (hBA : ∀ z,B z ⊆ A z)
    (hfull : restrictedCoordinateImage T.loopRows (fun i => (B (T.parent i) : Set D)) T.first =
      (B (T.parent T.first) : Set D)) (a : D) (ha : a ∈ B x) : path.Supports B a a := by
  have ha' : a ∈ B (T.parent T.first) := by simpa only [T.first_scope] using ha
  have himage : a ∈ restrictedCoordinateImage T.loopRows (fun i => (B (T.parent i) : Set D)) T.first :=
    hfull.symm ▸ ha'
  obtain ⟨row,hrow,hrowB,hfirst⟩ := himage
  exact (T.supports_iff B hBA a a).mpr ⟨row,hrow.1,hrowB,hfirst,hrow.2.symm.trans hfirst⟩

end ConstraintPath.AssignmentPresentation

omit [DecidableEq X] [DecidableEq D] in
theorem cycleConsistent_of_loop_supports (B : Domains X D)
    (hloop : ∀ x,∀ a ∈ B x,∀ path : ConstraintPath P x x,path.Supports B a a) :
    IsCycleConsistent P B := by
  refine ⟨?_,hloop⟩
  intro c hc i a ha
  let link : ConstraintLink P (c.scope i) (c.scope i) := ⟨c,hc,i,i,rfl,rfl⟩
  have h := hloop (c.scope i) a ha (.cons link (.nil _))
  obtain ⟨_,⟨u,hu,hadm,hfirst,_⟩,_⟩ := h
  exact ⟨u,hu,hadm,hfirst⟩

omit [DecidableEq X] [DecidableEq D] in
theorem cycleConsistent_minimal_absorbing [Fintype D]
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hw : Preserves Γ w)
    (term : AlgebraTerm r (Fin 2))
    (hmin : ∀ z,IsMinimalBinaryWith w (A.domains z) (B.domains z) term)
    (hcycle : IsCycleConsistent P A.domains)
    (hsol : ∃ φ ∈ P.Solutions,Respects B.domains φ) :
    IsCycleConsistent P B.domains := by
  apply cycleConsistent_of_loop_supports
  intro x a ha path
  let T := path.assignmentPresentation A.domains hw A.closed
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  have hfull := Ac.minimal_absorbing_coordinateImage Bc T.loopRows_closed
    (fun row hrow => T.in_domains row hrow.1) term
    (fun i => (hmin (T.parent i)).2.2.2.1)
    (T.loopRows_restriction_nonempty B.domains hBA hsol) T.first (T.loopRows_onto hcycle)
    (hmin (T.parent T.first))
  exact T.supports_of_full_loop_projection B.domains hBA hfull a ha

omit [DecidableEq X] [DecidableEq D] in
theorem cycleConsistent_minimal_center
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w)
    (hw : IsSpecialWeakNearUnanimity w)
    (hmin : ∀ z,IsMinimalNonemptySubuniverseOf (IsCenter (A.operation z)) (A.relative B z))
    (hcycle : IsCycleConsistent P A.domains)
    (hsol : ∃ φ ∈ P.Solutions,Respects B.domains φ) :
    IsCycleConsistent P B.domains := by
  apply cycleConsistent_of_loop_supports
  intro x a ha path
  let T := path.assignmentPresentation A.domains hΓ A.closed
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  have hfull := Ac.minimal_center_coordinateImage Bc (fun i => hBA (T.parent i)) hw T.loopRows_closed
    (fun row hrow => T.in_domains row hrow.1) (fun i => (hmin (T.parent i)).2.1)
    (T.loopRows_restriction_nonempty B.domains hBA hsol) T.first (T.loopRows_onto hcycle)
    (hmin (T.parent T.first))
  exact T.supports_of_full_loop_projection B.domains hBA hfull a ha

omit [DecidableEq X] [DecidableEq D] in
theorem cycleConsistent_minimal_linear
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w) (hr : 2 ≤ r)
    (hno : ∀ z,NoProperBinaryAbsorber (A.operation z))
    (hmin : ∀ z,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation z)) (A.relative B z))
    (hcycle : IsCycleConsistent P A.domains)
    (hsol : ∃ φ ∈ P.Solutions,Respects B.domains φ) :
    IsCycleConsistent P B.domains := by
  apply cycleConsistent_of_loop_supports
  intro x a ha path
  let T := path.assignmentPresentation A.domains hΓ A.closed
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  have hfull := Ac.minimal_linear_coordinateImage Bc (fun i => hBA (T.parent i)) hr T.loopRows_closed
    (fun row hrow => T.in_domains row hrow.1) (fun i => (hmin (T.parent i)).2.1)
    (T.loopRows_restriction_nonempty B.domains hBA hsol) T.first (T.loopRows_onto hcycle)
    (hno (T.parent T.first)) (hmin (T.parent T.first))
  exact T.supports_of_full_loop_projection B.domains hBA hfull a ha

end ImpDichotomy.CSP

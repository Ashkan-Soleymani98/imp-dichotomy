import ImpDichotomy.CSP.ParentProjectedSolutions
import ImpDichotomy.CSP.DomainAssignmentExtensions

/-!
# Literal solution and subdirectness pullback from the original projected witness

An actual witness solution is extended inside the original nonempty
current domains, then the checked parent-assignment theorem supplies the
copied solution. Every value at every copied variable is preserved by the
literal parent map. Subdirectness follows from these actual solutions.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

def parentWitnessVariable
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (y : U.vars) : (P.parentProjectedInstance U A parent hparent).vars :=
  ⟨parent y.val, Finset.mem_image.mpr ⟨y.val, y.property, rfl⟩⟩

theorem parentProjectedInstance_solution_pullback
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (hcover : ExpandedCovering (P.domainSystem A) (U.parentOnVars P parent hparent)
      (U.domainSystem (A.copy parent)))
    (hne : ∀ x : P.vars, (A.domains x.val).Nonempty)
    (hdomains : ∀ y ∈ U.vars, U.domains y = A.domains (parent y))
    {φ : (P.parentProjectedInstance U A parent hparent).vars → D}
    (hφ : φ ∈ (P.parentProjectedInstance U A parent hparent).Solutions) :
    (fun y : U.vars => φ (P.parentWitnessVariable U A parent hparent y)) ∈ U.Solutions := by
  classical
  let R := P.parentProjectedInstance U A parent hparent
  have hsub := (P.parentProjectedInstance_isProjected U A parent hparent).1
  have hφA : ∀ x : R.vars, φ x ∈ A.domains x.val := by
    intro x
    rw [hA]
    exact hφ.1 x
  obtain ⟨a, ha⟩ := exists_domain_assignment_extension hsub A.domains hne φ hφA
  have heq : P.parentProjectedAssignment U A parent hparent a = φ := funext ha
  have hnative := P.parentProjectedAssignment_gives_native_solution U A hA parent hparent hcover a
    (heq.symm ▸ hφ)
  have hscoped := (U.domainSystem_solutions_iff (A.copy parent)
    (fun y => a (U.parentOnVars P parent hparent y))).mp hnative
  have hvalues : (fun y : U.vars => (a (U.parentOnVars P parent hparent y)).val) =
      (fun y : U.vars => φ (P.parentWitnessVariable U A parent hparent y)) := by
    funext y
    exact ha (P.parentWitnessVariable U A parent hparent y)
  rw [hvalues] at hscoped
  exact ⟨fun y => by rw [hdomains y.val y.property]; exact hscoped.1 y, hscoped.2⟩

theorem parentProjectedInstance_subdirect_pullback
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (hcover : ExpandedCovering (P.domainSystem A) (U.parentOnVars P parent hparent)
      (U.domainSystem (A.copy parent)))
    (hne : ∀ x : P.vars, (A.domains x.val).Nonempty)
    (hdomains : ∀ y ∈ U.vars, U.domains y = A.domains (parent y))
    (hsub : (P.parentProjectedInstance U A parent hparent).HasSubdirectSolutions) :
    U.HasSubdirectSolutions := by
  intro y a ha
  let x := P.parentWitnessVariable U A parent hparent y
  have haR : a ∈ (P.parentProjectedInstance U A parent hparent).domains x.val := by
    change a ∈ P.domains (parent y.val)
    rw [← hA, ← hdomains y.val y.property]
    exact ha
  obtain ⟨φ, hφ, hvalue⟩ := hsub x a haR
  exact ⟨_, P.parentProjectedInstance_solution_pullback U A hA parent hparent hcover hne hdomains hφ, hvalue⟩

end ImpDichotomy.CSP.ScopedInstance

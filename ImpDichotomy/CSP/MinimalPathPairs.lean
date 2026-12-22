import ImpDichotomy.CSP.MinimalPairProjections
import ImpDichotomy.CSP.MinimalCycleConsistency

/-! # Full endpoint pairs survive actual minimal nonlinear path restrictions -/

namespace ImpDichotomy.CSP

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D} {x y : X}

namespace ConstraintPath.AssignmentPresentation

theorem full_pair_rows {domains : Domains X D} {path : ConstraintPath P x y}
    (T : path.AssignmentPresentation domains w)
    (hfull : ∀ a∈domains x,∀ b∈domains y,path.Supports domains a b) :
    ∀ a∈domains (T.parent T.first),∀ b∈domains (T.parent T.last),
      ∃ row∈T.rows,row T.first=a ∧ row T.last=b := by
  intro a ha b hb
  rw [T.first_scope] at ha
  rw [T.last_scope] at hb
  obtain ⟨row,hrow,_,hfirst,hlast⟩ :=
    (T.supports_iff domains (fun _ => Finset.Subset.refl _) a b).mp (hfull a ha b hb)
  exact ⟨row,hrow,hfirst,hlast⟩

theorem restricted_rows_nonempty {domains : Domains X D} {path : ConstraintPath P x y}
    (T : path.AssignmentPresentation domains w) (B : Domains X D) (hBA : ∀ z,B z⊆domains z)
    (hsol : ∃ φ∈P.Solutions,Respects B φ) :
    ∃ row∈T.rows,∀ i,row i∈B (T.parent i) := by
  classical
  obtain ⟨φ,hφ,hφB⟩ := hsol
  obtain ⟨row,hrow,hrowB,_,_⟩ := (T.supports_iff B hBA _ _).mp (path.supports_of_solution hφ hφB)
  exact ⟨row,hrow,hrowB⟩

theorem supports_of_full_restricted_pair {domains : Domains X D} {path : ConstraintPath P x y}
    (T : path.AssignmentPresentation domains w) (B : Domains X D) (hBA : ∀ z,B z⊆domains z)
    (hrows : ∀ a∈B (T.parent T.first),∀ b∈B (T.parent T.last),
      ∃ row∈T.rows,(∀ i,row i∈B (T.parent i)) ∧ row T.first=a ∧ row T.last=b) :
    ∀ a∈B x,∀ b∈B y,path.Supports B a b := by
  intro a ha b hb
  have ha' : a∈B (T.parent T.first) := by rwa [T.first_scope]
  have hb' : b∈B (T.parent T.last) := by rwa [T.last_scope]
  obtain ⟨row,hrow,hrowB,hfirst,hlast⟩ := hrows a ha' b hb'
  exact (T.supports_iff B hBA a b).mpr ⟨row,hrow,hrowB,hfirst,hlast⟩

end ConstraintPath.AssignmentPresentation

theorem ConstraintPath.full_pair_minimal_absorbing
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w) (hid : IsIdempotent w)
    (term : AlgebraTerm r (Fin 2)) (hmin : ∀ z,IsMinimalBinaryWith w (A.domains z) (B.domains z) term)
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) (path : ConstraintPath P x y)
    (hfull : ∀ a∈A.domains x,∀ b∈A.domains y,path.Supports A.domains a b) :
    ∀ a∈B.domains x,∀ b∈B.domains y,path.Supports B.domains a b := by
  let T := path.assignmentPresentation A.domains hΓ A.closed
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  apply T.supports_of_full_restricted_pair B.domains hBA
  exact Ac.minimal_absorbing_pairProjection Bc (fun i => hBA (T.parent i)) hid term
    (fun i => hmin (T.parent i)) T.closed T.in_domains
    (T.restricted_rows_nonempty B.domains hBA hsol) T.first T.last (T.full_pair_rows hfull)

theorem ConstraintPath.full_pair_minimal_center
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w)
    (hw : IsSpecialWeakNearUnanimity w)
    (hmin : ∀ z,IsMinimalNonemptySubuniverseOf (IsCenter (A.operation z)) (A.relative B z))
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) (path : ConstraintPath P x y)
    (hfull : ∀ a∈A.domains x,∀ b∈A.domains y,path.Supports A.domains a b) :
    ∀ a∈B.domains x,∀ b∈B.domains y,path.Supports B.domains a b := by
  let T := path.assignmentPresentation A.domains hΓ A.closed
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  apply T.supports_of_full_restricted_pair B.domains hBA
  exact Ac.minimal_center_pairProjection Bc (fun i => hBA (T.parent i)) hw
    (fun i => hmin (T.parent i)) T.closed T.in_domains
    (T.restricted_rows_nonempty B.domains hBA hsol) T.first T.last (T.full_pair_rows hfull)

theorem ConstraintPath.full_pair_minimal_linear
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w)
    (hid : IsIdempotent w) (hr : 2≤r) (hno : ∀ z,NoProperBinaryAbsorber (A.operation z))
    (hmin : ∀ z,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation z)) (A.relative B z))
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) (path : ConstraintPath P x y)
    (hfull : ∀ a∈A.domains x,∀ b∈A.domains y,path.Supports A.domains a b) :
    ∀ a∈B.domains x,∀ b∈B.domains y,path.Supports B.domains a b := by
  let T := path.assignmentPresentation A.domains hΓ A.closed
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  apply T.supports_of_full_restricted_pair B.domains hBA
  exact Ac.minimal_linear_pairProjection Bc (fun i => hBA (T.parent i)) hid hr
    (fun i => hno (T.parent i)) (fun i => hmin (T.parent i)) T.closed T.in_domains
    (T.restricted_rows_nonempty B.domains hBA hsol) T.first T.last (T.full_pair_rows hfull)

end ImpDichotomy.CSP

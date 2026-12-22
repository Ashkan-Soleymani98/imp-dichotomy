import ImpDichotomy.CSP.NativeMinimalSubdirectRestrictions
import ImpDichotomy.CSP.MinimalDomainProjections
import ImpDichotomy.CSP.CopiedReductions

/-!
# Source 8.5 for actual copied minimal strategy domains

The coordinate certificates come from `IsMinimalReductionOfType` itself.
The new native system may have any finite number of copied variables and
any actual compatible constraints.  Its original global solutions must
be subdirect, and its actual restriction must be nonempty.  No domain
extension or subdirectness principle is assumed for the restricted system.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X Y D : Type} [DecidableEq X] [Fintype Y] [Fintype D]
  {k l : ℕ} {w : (Fin k → D) → D}

def System.valueSolutions {E : Y → Finset D}
    (Q : System Y (fun y => (E y : Set D)) l) : Set (Y → D) :=
  (fun a y => (a y).val) '' Q.Solutions

omit [DecidableEq X] [Fintype Y] [Fintype D] in
theorem System.valueSolutions_closed {E : Y → Finset D}
    (hE : ∀ y, IsSubuniverse w (E y : Set D))
    {Q : System Y (fun y => (E y : Set D)) l}
    (hQ : Q.PreservedBy (fun y => restrictedOperation (hE y))) :
    IsSubuniverse (powerOperation w) Q.valueSolutions := by
  intro rows hrows
  choose a ha heq using hrows
  refine ⟨Relations.productOperation (fun y => restrictedOperation (hE y)) a,
    System.solutions_closed hQ a ha, ?_⟩
  funext y
  change w (fun j => (a j y).val) = w (fun j => rows j y)
  exact congrArg w (funext (fun j => congrFun (heq j) y))

omit [DecidableEq X] [Fintype Y] [Fintype D] in
theorem System.valueSolutions_inside {E : Y → Finset D}
    (Q : System Y (fun y => (E y : Set D)) l) :
    ∀ row ∈ Q.valueSolutions, ∀ y, row y ∈ E y := by
  rintro row ⟨a, _, rfl⟩ y
  exact (a y).property

omit [DecidableEq X] [Fintype Y] [Fintype D] in
theorem System.valueSolutions_onto {E : Y → Finset D}
    {Q : System Y (fun y => (E y : Set D)) l}
    (hsub : IsSubdirectRelation Q.Solutions) (root : Y) :
    ∀ b ∈ E root, ∃ row ∈ Q.valueSolutions, row root = b := by
  intro b hb
  obtain ⟨a, ha, hroot⟩ := hsub root ⟨b, hb⟩
  exact ⟨fun y => (a y).val, ⟨a, ha, rfl⟩, congrArg Subtype.val hroot⟩

omit [DecidableEq X] [Fintype Y] [Fintype D] in
theorem System.restrictDomains_subdirect_of_valueImages {E G : Y → Finset D}
    {Q : System Y (fun y => (E y : Set D)) l}
    (himages : ∀ y, restrictedCoordinateImage Q.valueSolutions
      (fun z => (G z : Set D)) y = (G y : Set D)) :
    IsSubdirectRelation (Q.restrictDomains (fun y => {a | a.val ∈ G y})).Solutions := by
  intro y b
  have hb : b.val.val ∈ restrictedCoordinateImage Q.valueSolutions
      (fun z => (G z : Set D)) y := (himages y).symm ▸ b.property
  obtain ⟨row, ⟨a, ha, hrow⟩, hrowG, hroot⟩ := hb
  have haG : ∀ z, (a z).val ∈ G z := by
    intro z
    have heq : (a z).val = row z := congrFun hrow z
    rw [heq]
    exact hrowG z
  refine ⟨fun z => ⟨a z, haG z⟩, ha, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (congrFun hrow y).trans hroot

omit [DecidableEq X] in
theorem IsMinimalReductionOfType.copied_native_subdirect
    {P : ScopedInstance X D} {A B : ClosedDomains (X := X) w}
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A B)
    (parent : Y → X) (hparent : ∀ y, parent y ∈ P.vars)
    {Q : System Y (fun y => (A.domains (parent y) : Set D)) l}
    (hQ : Q.PreservedBy (fun y => A.operation (parent y)))
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsub : IsSubdirectRelation Q.Solutions)
    (hne : (Q.restrictedSolutions (fun y => A.relative B (parent y))).Nonempty) :
    IsSubdirectRelation (Q.restrictDomains (fun y => A.relative B (parent y))).Solutions := by
  classical
  let Ac := A.copy parent
  let Bc := B.copy parent
  have hraw : IsSubuniverse (powerOperation w) Q.valueSolutions :=
    System.valueSolutions_closed (fun y => A.closed (parent y)) hQ
  have hrawne : ∃ row ∈ Q.valueSolutions, ∀ y, row y ∈ Bc.domains y := by
    obtain ⟨a, ha, haB⟩ := hne
    exact ⟨fun y => (a y).val, ⟨a, ha, rfl⟩, haB⟩
  have hinside := Q.valueSolutions_inside
  have honto := System.valueSolutions_onto hsub
  cases kind with
  | absorbing =>
      obtain ⟨term, ht⟩ := hmin.2
      apply System.restrictDomains_subdirect_of_valueImages (G := Bc.domains)
      intro y
      exact Ac.minimal_absorbing_coordinateImage Bc hraw hinside term
        (fun z => (ht (parent z) (hparent z)).2.2.2.1) hrawne y (honto y)
        (ht (parent y) (hparent y))
  | central =>
      apply System.restrictDomains_subdirect_of_valueImages (G := Bc.domains)
      intro y
      exact Ac.minimal_center_coordinateImage Bc (fun z => hmin.1.1 (parent z)) hw
        hraw hinside (fun z => (hmin.2 (parent z) (hparent z)).2.1)
        hrawne y (honto y) (hmin.2 (parent y) (hparent y))
  | pc =>
      exact System.minimal_pc_restriction_subdirect hQ
        (fun y => restrictedOperation_isSpecialWeakNearUnanimity (A.closed (parent y)) hw)
        (fun y => (hmin.1.2 (parent y) (hparent y)).1)
        (fun y => (hmin.1.2 (parent y) (hparent y)).2.1) hsub _
        (fun y => hmin.2 (parent y) (hparent y)) hne
  | linear =>
      apply System.restrictDomains_subdirect_of_valueImages (G := Bc.domains)
      intro y
      exact Ac.minimal_linear_coordinateImage Bc (fun z => hmin.1.1 (parent z)) hk
        hraw hinside (fun z => (hmin.2 (parent z) (hparent z)).2.1)
        hrawne y (honto y) (hmin.1.2 (parent y) (hparent y)).1
        (hmin.2 (parent y) (hparent y))

end ImpDichotomy.CSP.Heterogeneous

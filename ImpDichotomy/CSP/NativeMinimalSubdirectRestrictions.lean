import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.PCMinimalSubdirectRestrictions
import ImpDichotomy.CSP.LinearCoordinateProjections

/-!
# Actual minimal restrictions of a subdirect native solution relation

These are the four cases of source 8.5 for finite heterogeneous systems.
The hypotheses concern actual solutions, the actual common absorbing
term, and inclusion-minimal nonempty coordinate domains.  In particular,
one-consistency is not substituted for subdirectness of the original
global solution relation.  The conclusion is subdirectness of the literal
domain-restricted system, including unused variables and nullaries.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x, (Fin k → A x) → A x}

theorem System.restrictDomains_subdirect_of_coordinateImages
    (D : ∀ x, Set (A x))
    (himages : ∀ x, restrictedCoordinateImage P.Solutions D x = D x) :
    IsSubdirectRelation (P.restrictDomains D).Solutions := by
  intro x a
  have ha : a.val ∈ restrictedCoordinateImage P.Solutions D x :=
    (himages x).symm ▸ a.property
  obtain ⟨row, hrow, hrowD, hroot⟩ := ha
  exact ⟨fun y => ⟨row y, hrowD y⟩, hrow, Subtype.ext hroot⟩

theorem System.minimal_absorbing_restriction_subdirect
    (hP : P.PreservedBy w) (hsub : IsSubdirectRelation P.Solutions)
    (D : ∀ x, Set (A x)) (term : AlgebraTerm k (Fin 2))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf
      (fun B => IsSubuniverse (w x) B ∧ AbsorbsWith (w x) Set.univ B term) (D x))
    (hne : (P.restrictedSolutions D).Nonempty) :
    IsSubdirectRelation (P.restrictDomains D).Solutions := by
  apply System.restrictDomains_subdirect_of_coordinateImages D
  intro x
  exact minimal_absorbing_restrictedCoordinateImage w (System.solutions_closed hP) D
    (fun y => (hD y).2.1.1) term (fun y => (hD y).2.1.2) hne x (hsub x) (hD x)

theorem System.minimal_central_restriction_subdirect [Fintype X]
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hsub : IsSubdirectRelation P.Solutions) (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsCenter (w x)) (D x))
    (hne : (P.restrictedSolutions D).Nonempty) :
    IsSubdirectRelation (P.restrictDomains D).Solutions := by
  apply System.restrictDomains_subdirect_of_coordinateImages D
  intro x
  exact minimal_center_restrictedCoordinateImage w hw (System.solutions_closed hP) D
    (fun y => (hD y).2.1) hne x (hsub x) (hD x)

theorem System.minimal_pc_restriction_subdirect [Fintype X] [∀ x, Finite (A x)]
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hno : ∀ x, NoProperBinaryAbsorber (w x)) (hnc : ∀ x, NoProperCenter (w x))
    (hsub : IsSubdirectRelation P.Solutions) (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w x)) (D x))
    (hne : (P.restrictedSolutions D).Nonempty) :
    IsSubdirectRelation (P.restrictDomains D).Solutions := by
  classical
  letI (x : X) : Fintype (A x) := Fintype.ofFinite _
  have hfull := pc_minimal_subdirect_restriction w hw hno hnc D hD
    (System.solutions_closed hP) hsub hne
  intro x a
  obtain ⟨row, hrow, hrowD, hroot⟩ := hfull x a.val a.property
  exact ⟨fun y => ⟨row y, hrowD y⟩, hrow, Subtype.ext hroot⟩

theorem System.minimal_linear_restriction_subdirect [Fintype X] [∀ x, Finite (A x)]
    (hP : P.PreservedBy w) (hk : 2 ≤ k)
    (hno : ∀ x, NoProperBinaryAbsorber (w x))
    (hsub : IsSubdirectRelation P.Solutions) (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (D x))
    (hne : (P.restrictedSolutions D).Nonempty) :
    IsSubdirectRelation (P.restrictDomains D).Solutions := by
  classical
  letI (x : X) : Fintype (A x) := Fintype.ofFinite _
  apply System.restrictDomains_subdirect_of_coordinateImages D
  intro x
  exact minimal_linear_restrictedCoordinateImage w hk (System.solutions_closed hP) D
    (fun y => (hD y).2.1) hne x (hsub x) (hno x) (hD x)

end ImpDichotomy.CSP.Heterogeneous

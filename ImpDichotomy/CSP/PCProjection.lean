import ImpDichotomy.CSP.RootPCFamilyImages
import ImpDichotomy.CSP.PCPinnedFibers

/-!
# Projection of an actual nonempty PC restriction

This is the nonempty form of Zhuk Corollary 7.13.2. Every supplied PC
subuniverse is expanded into its actual finite PC congruence classes.
The original root coordinate and all quotient coordinates form an actual
compatible subdirect image. Pinning the latter to the specified classes
is exactly the restricted root projection. The proved pinned-fiber theorem
then gives an actual PC presentation. The total theorem records an empty
projection explicitly instead of silently classifying it.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

def restrictedCoordinateProjection (C : ∀ i, Set (A i)) (R : Set (∀ i, A i)) (root : I) : Set (A root) :=
  {d | ∃ row ∈ R, (∀ i, row i ∈ C i) ∧ row root = d}

theorem pc_nonempty_restricted_projection_isPC
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsPCSubuniverse (w i) (C i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (root : I)
    (hno : NoProperBinaryAbsorber (w root)) (hnc : NoProperCenter (w root))
    (hne : (restrictedCoordinateProjection C R root).Nonempty) :
    IsPCSubuniverse (w root) (restrictedCoordinateProjection C R root) := by
  classical
  let P := PCFamilyPresentation.ofSubuniverses w C hC
  let S := P.rootImageRelation root R
  let v := P.rootOperation root
  have hS := P.rootImageRelation_closed root hR
  have hSsub := P.rootImageRelation_subdirect root hsub
  have hv (q : Option P.Index) : IsSpecialWeakNearUnanimity (v q) := by
    cases q with
    | none => exact hw root
    | some q => exact P.special hw q
  have hnoV (q : Option P.Index) : NoProperBinaryAbsorber (v q) := by
    cases q with
    | none => exact hno
    | some q => exact P.no_binary q
  have hncV (q : Option P.Index) : NoProperCenter (v q) := by
    cases q with
    | none => exact hnc
    | some q => exact P.no_center q
  have hpcV (q : Option P.Index) (hq : q ≠ none) : PolynomiallyComplete (v q) := by
    cases q with
    | none => exact (hq rfl).elim
    | some q => exact P.polynomiallyComplete q
  obtain ⟨d₀, row₀, hrow₀, hrow₀C, hroot₀⟩ := hne
  let base := P.rootPinnedTuple root d₀
  have hbase : base ∈ S := by
    refine ⟨row₀, hrow₀, ?_⟩
    funext q
    cases q with
    | none => exact hroot₀
    | some q => exact congrFun ((P.all_mem_iff row₀).mp hrow₀C) q
  have hpinne : ({d : P.RootCarrier root none | Function.update base none d ∈ S} :
      Set (P.RootCarrier root none)).Nonempty := by
    refine ⟨d₀, ?_⟩
    change Function.update (P.rootPinnedTuple root d₀) none d₀ ∈ S
    rw [P.rootPinnedTuple_update root d₀ d₀]
    exact hbase
  have hfiber := pc_nonempty_pinned_fiber_isPC v hv hnoV hncV none hpcV hS hSsub base hpinne
  have heq : {d : A root | Function.update base none d ∈ S} = restrictedCoordinateProjection C R root := by
    ext d
    change Function.update base none d ∈ S ↔ d ∈ restrictedCoordinateProjection C R root
    rw [show base = P.rootPinnedTuple root d₀ from rfl, P.rootPinnedTuple_update root d₀ d]
    constructor
    · rintro ⟨row, hrow, heq⟩
      refine ⟨row, hrow, (P.all_mem_iff row).mpr ?_, ?_⟩
      · funext q
        exact congrFun heq (some q)
      · exact congrFun heq none
    · rintro ⟨row, hrow, hrowC, hroot⟩
      refine ⟨row, hrow, ?_⟩
      funext q
      cases q with
      | none => exact hroot
      | some q => exact congrFun ((P.all_mem_iff row).mp hrowC) q
  change IsPCSubuniverse (w root) {d : A root | Function.update base none d ∈ S} at hfiber
  rw [heq] at hfiber
  exact hfiber

theorem pc_restricted_projection_isPC_or_empty
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsPCSubuniverse (w i) (C i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (root : I)
    (hno : NoProperBinaryAbsorber (w root)) (hnc : NoProperCenter (w root)) :
    restrictedCoordinateProjection C R root = ∅ ∨
      IsPCSubuniverse (w root) (restrictedCoordinateProjection C R root) := by
  classical
  by_cases hne : (restrictedCoordinateProjection C R root).Nonempty
  · exact Or.inr (pc_nonempty_restricted_projection_isPC w hw C hC hR hsub root hno hnc hne)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end ImpDichotomy.CSP.AlgebraicReductions

import ImpDichotomy.CSP.LinearCoordinateProjections
import ImpDichotomy.CSP.ReductionStrategy

/-!
# Minimal finite domain restrictions retain a full displayed projection

These are the absorbing, central and linear branches of source 8.3 for
an actual compatible solution relation. Only the displayed original
projection is required to be full; nonemptiness of the actual restricted
relation is retained. The absorbing branch uses exactly the original
fixed binary term and finite-domain minimality.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Relations

variable {I D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}

def ClosedDomains.liftedRelation (A : ClosedDomains (X := I) w) (R : Set (I → D)) :
    Set (∀ i,(A.domains i : Set D)) := {row | (fun i => (row i).val) ∈ R}

omit [Fintype D] in
theorem ClosedDomains.liftedRelation_closed (A : ClosedDomains (X := I) w)
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R) :
    IsSubuniverse (Relations.productOperation (fun i => A.operation i)) (A.liftedRelation R) := by
  intro rows hrows
  exact hR (fun j i => (rows j i).val) hrows

omit [Fintype D] in
theorem ClosedDomains.liftedRelation_onto (A : ClosedDomains (X := I) w)
    {R : Set (I → D)} (hRin : ∀ row ∈ R,∀ i,row i ∈ A.domains i) (root : I)
    (honto : ∀ a ∈ A.domains root,∃ row ∈ R,row root=a)
    (a : (A.domains root : Set D)) :
    ∃ row ∈ A.liftedRelation R,row root=a := by
  obtain ⟨row,hrow,hroot⟩ := honto a.val a.property
  exact ⟨(fun i => ⟨row i,hRin row hrow i⟩),hrow,Subtype.ext hroot⟩

omit [Fintype D] in
theorem ClosedDomains.liftedRelation_restriction_nonempty
    (A B : ClosedDomains (X := I) w) {R : Set (I → D)}
    (hRin : ∀ row ∈ R,∀ i,row i ∈ A.domains i)
    (hne : ∃ row ∈ R,∀ i,row i ∈ B.domains i) :
    ∃ row ∈ A.liftedRelation R,∀ i,row i ∈ A.relative B i := by
  obtain ⟨row,hrow,hrowB⟩ := hne
  exact ⟨(fun i => ⟨row i,hRin row hrow i⟩),hrow,hrowB⟩

omit [Fintype D] in
theorem ClosedDomains.coordinateImage_eq_of_lifted_eq
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B) (R : Set (I → D)) (root : I)
    (heq : restrictedCoordinateImage (A.liftedRelation R) (fun i => A.relative B i) root = A.relative B root) :
    restrictedCoordinateImage R (fun i => (B.domains i : Set D)) root = (B.domains root : Set D) := by
  apply Set.Subset.antisymm (restrictedCoordinateImage_subset R _ root)
  intro a ha
  let a' : (A.domains root : Set D) := ⟨a,hBA root ha⟩
  have ha' : a' ∈ restrictedCoordinateImage (A.liftedRelation R) (fun i => A.relative B i) root :=
    heq.symm ▸ ha
  obtain ⟨row,hrow,hrowB,hroot⟩ := ha'
  exact ⟨(fun i => (row i).val),hrow,hrowB,congrArg Subtype.val hroot⟩

theorem ClosedDomains.minimal_absorbing_coordinateImage
    (A B : ClosedDomains (X := I) w) {R : Set (I → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row ∈ R,∀ i,row i ∈ A.domains i)
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i,AbsorbsWith w (A.domains i : Set D) (B.domains i : Set D) term)
    (hne : ∃ row ∈ R,∀ i,row i ∈ B.domains i) (root : I)
    (honto : ∀ a ∈ A.domains root,∃ row ∈ R,row root=a)
    (hmin : IsMinimalBinaryWith w (A.domains root) (B.domains root) term) :
    restrictedCoordinateImage R (fun i => (B.domains i : Set D)) root = (B.domains root : Set D) := by
  classical
  let f : OperationHom (powerOperation w) w := ⟨fun row => row root,fun _ => rfl⟩
  have hfull : f '' R = (A.domains root : Set D) := by
    ext a
    constructor
    · rintro ⟨row,hrow,rfl⟩
      exact hRin row hrow root
    · rintro ha
      obtain ⟨row,hrow,hroot⟩ := honto a ha
      exact ⟨row,hrow,hroot⟩
  have himage : f '' (R ∩ coordinateSubset (fun i => (B.domains i : Set D))) =
      restrictedCoordinateImage R (fun i => (B.domains i : Set D)) root := by
    ext a
    constructor
    · rintro ⟨row,⟨hrow,hrowB⟩,hroot⟩
      exact ⟨row,hrow,hrowB,hroot⟩
    · rintro ⟨row,hrow,hrowB,hroot⟩
      exact ⟨row,⟨hrow,hrowB⟩,hroot⟩
  have hbinary := (binary_restriction_absorbs term R hR
    (fun i => (A.domains i : Set D)) (fun i => (B.domains i : Set D)) B.closed hterm hRin).image f
  rw [hfull,himage] at hbinary
  have ht := absorbsWith_image f Set.inter_subset_left term
    (restriction_absorbsWith term R hR (fun i => (A.domains i : Set D))
      (fun i => (B.domains i : Set D)) hterm hRin)
  rw [hfull,himage] at ht
  let S := restrictedCoordinateImage R (fun i => (B.domains i : Set D)) root
  let T : Finset D := (Set.toFinite S).toFinset
  have hcoe : (T : Set D)=S := Set.Finite.coe_toFinset _
  have hTne : T.Nonempty := by
    change (T : Set D).Nonempty
    rw [hcoe]
    exact restrictedCoordinateImage_nonempty hne root
  have hTB : T ⊆ B.domains root := by
    intro a ha
    have haS : a ∈ S := by rw [← hcoe]; exact ha
    exact restrictedCoordinateImage_subset R _ root haS
  have hTc : IsSubuniverse w (T : Set D) := hcoe.symm ▸ hbinary.closed
  have hTt : AbsorbsWith w (A.domains root : Set D) (T : Set D) term := hcoe.symm ▸ ht
  have hTeq := hmin.2.2.2.2 T hTne hTB hTc hTt
  change S=(B.domains root : Set D)
  rw [← hcoe,hTeq]

omit [Fintype D] in
theorem ClosedDomains.minimal_center_coordinateImage [Fintype I]
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B)
    (hw : IsSpecialWeakNearUnanimity w) {R : Set (I → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row ∈ R,∀ i,row i ∈ A.domains i)
    (hcenter : ∀ i,IsCenter (A.operation i) (A.relative B i))
    (hne : ∃ row ∈ R,∀ i,row i ∈ B.domains i) (root : I)
    (honto : ∀ a ∈ A.domains root,∃ row ∈ R,row root=a)
    (hmin : IsMinimalNonemptySubuniverseOf (IsCenter (A.operation root)) (A.relative B root)) :
    restrictedCoordinateImage R (fun i => (B.domains i : Set D)) root = (B.domains root : Set D) := by
  apply A.coordinateImage_eq_of_lifted_eq B hBA R root
  exact minimal_center_restrictedCoordinateImage (fun i => A.operation i)
    (fun i => restrictedOperation_isSpecialWeakNearUnanimity (A.closed i) hw)
    (A.liftedRelation_closed hR) (fun i => A.relative B i) hcenter
    (A.liftedRelation_restriction_nonempty B hRin hne) root (A.liftedRelation_onto hRin root honto) hmin

omit [Fintype D] in
theorem ClosedDomains.minimal_linear_coordinateImage [Fintype I]
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B) (hr : 2 ≤ r)
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row ∈ R,∀ i,row i ∈ A.domains i)
    (hlinear : ∀ i,IsLinearSubuniverse (A.operation i) (A.relative B i))
    (hne : ∃ row ∈ R,∀ i,row i ∈ B.domains i) (root : I)
    (honto : ∀ a ∈ A.domains root,∃ row ∈ R,row root=a)
    (hno : NoProperBinaryAbsorber (A.operation root))
    (hmin : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation root)) (A.relative B root)) :
    restrictedCoordinateImage R (fun i => (B.domains i : Set D)) root = (B.domains root : Set D) := by
  apply A.coordinateImage_eq_of_lifted_eq B hBA R root
  exact minimal_linear_restrictedCoordinateImage (fun i => A.operation i) hr
    (A.liftedRelation_closed hR) (fun i => A.relative B i) hlinear
    (A.liftedRelation_restriction_nonempty B hRin hne) root (A.liftedRelation_onto hRin root honto) hno hmin

end ImpDichotomy.CSP.ScopedInstance

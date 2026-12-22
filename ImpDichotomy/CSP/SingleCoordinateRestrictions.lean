import ImpDichotomy.CSP.StructuralTransport

/-!
# Actual one-coordinate central and PC domain restrictions

The smaller finite domain is the actual image of a subuniverse in the
current domain algebra. Every other domain is retained. Nonemptiness is
explicit at the selected domain and at every occurring original domain.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ClosedDomains

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}

noncomputable def coordinateImage (A : ClosedDomains (X := X) w) (x : X)
    (C : Set (A.domains x : Set D)) : Finset D :=
  (Subtype.val '' C).toFinite.toFinset

theorem mem_coordinateImage (A : ClosedDomains (X := X) w) (x : X)
    (C : Set (A.domains x : Set D)) (d : D) :
    d ∈ A.coordinateImage x C ↔ ∃ a ∈ C, a.val = d := by
  classical
  exact Set.Finite.mem_toFinset _

noncomputable def restrictCoordinate (A : ClosedDomains (X := X) w) (x : X)
    (C : Set (A.domains x : Set D)) (hC : IsSubuniverse (A.operation x) C) :
    ClosedDomains (X := X) w := by
  classical
  refine ⟨fun y => if y = x then A.coordinateImage x C else A.domains y, ?_⟩
  intro y
  by_cases hy : y = x
  · subst y
    have himage := (restrictedInclusionHom (A.closed x)).image_isSubuniverse hC
    have heq : (A.coordinateImage x C : Set D) = Subtype.val '' C := by
      ext d
      exact A.mem_coordinateImage x C d
    change IsSubuniverse w ((if x = x then A.coordinateImage x C else A.domains x : Finset D) : Set D)
    rw [if_pos rfl]
    rw [heq]
    exact himage
  · simpa only [if_neg hy] using A.closed y

theorem restrictCoordinate_subset (A : ClosedDomains (X := X) w) (x : X)
    (C : Set (A.domains x : Set D)) (hC : IsSubuniverse (A.operation x) C) :
    A.subset (A.restrictCoordinate x C hC) := by
  classical
  intro y d hd
  by_cases hy : y = x
  · subst y
    have hd' : d ∈ A.coordinateImage x C := by simpa only [restrictCoordinate, if_pos rfl] using hd
    obtain ⟨a, _, rfl⟩ := (A.mem_coordinateImage x C d).mp hd'
    exact a.property
  · simpa only [restrictCoordinate, if_neg hy] using hd

theorem mem_restrictCoordinate_self (A : ClosedDomains (X := X) w) (x : X)
    (C : Set (A.domains x : Set D)) (hC : IsSubuniverse (A.operation x) C) (d : D) :
    d ∈ (A.restrictCoordinate x C hC).domains x ↔ ∃ a ∈ C, a.val = d := by
  classical
  change d ∈ (if x = x then A.coordinateImage x C else A.domains x) ↔ _
  rw [if_pos rfl, A.mem_coordinateImage]

theorem relative_restrictCoordinate_self (A : ClosedDomains (X := X) w) (x : X)
    (C : Set (A.domains x : Set D)) (hC : IsSubuniverse (A.operation x) C) :
    A.relative (A.restrictCoordinate x C hC) x = C := by
  classical
  ext a
  change a.val ∈ (if x = x then A.coordinateImage x C else A.domains x) ↔ a ∈ C
  rw [if_pos rfl, A.mem_coordinateImage]
  exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.ext hba : b = a) ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

theorem relative_restrictCoordinate_other (A : ClosedDomains (X := X) w) (x y : X)
    (C : Set (A.domains x : Set D)) (hC : IsSubuniverse (A.operation x) C) (hy : y ≠ x) :
    A.relative (A.restrictCoordinate x C hC) y = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro a
  change a.val ∈ if y = x then A.coordinateImage x C else A.domains y
  simpa only [if_neg hy] using a.property

theorem restrictCoordinate_nonempty (A : ClosedDomains (X := X) w) {P : ScopedInstance X D}
    (hA : ∀ y ∈ P.vars, (A.domains y).Nonempty) (x : X)
    (C : Set (A.domains x : Set D)) (hC : IsSubuniverse (A.operation x) C) (hCne : C.Nonempty) :
    ∀ y ∈ P.vars, ((A.restrictCoordinate x C hC).domains y).Nonempty := by
  classical
  intro y hy
  by_cases hyx : y = x
  · subst y
    obtain ⟨a, ha⟩ := hCne
    refine ⟨a.val, ?_⟩
    change a.val ∈ if x = x then A.coordinateImage x C else A.domains x
    rw [if_pos rfl, A.mem_coordinateImage]
    exact ⟨a, ha, rfl⟩
  · simpa only [restrictCoordinate, if_neg hyx] using hA y hy

theorem restrictCoordinate_central (A : ClosedDomains (X := X) w) {P : ScopedInstance X D}
    (hw : IsSpecialWeakNearUnanimity w) (hA : ∀ y ∈ P.vars, (A.domains y).Nonempty)
    (x : X) (C : Set (A.domains x : Set D)) (hC : IsCenter (A.operation x) C) :
    HasReductionType P .central A (A.restrictCoordinate x C hC.closed) := by
  classical
  refine ⟨A.restrictCoordinate_subset x C hC.closed, ?_⟩
  intro y hy
  by_cases hyx : y = x
  · subst y
    rw [A.relative_restrictCoordinate_self]
    exact hC
  · rw [A.relative_restrictCoordinate_other x y C hC.closed hyx]
    obtain ⟨a, ha⟩ := hA y hy
    letI : Nonempty (A.domains y : Set D) := ⟨⟨a, ha⟩⟩
    exact univ_isCenter (restrictedOperation_isSpecialWeakNearUnanimity _ hw)

theorem restrictCoordinate_pc (A : ClosedDomains (X := X) w) {P : ScopedInstance X D}
    (hw : IsSpecialWeakNearUnanimity w)
    (hno : ∀ y ∈ P.vars, NoProperBinaryAbsorber (A.operation y) ∧ NoProperCenter (A.operation y))
    (x : X) (C : Set (A.domains x : Set D)) (hC : IsPCSubuniverse (A.operation x) C) :
    HasReductionType P .pc A
      (A.restrictCoordinate x C (hC.closed (restrictedOperation_idempotent (A.closed x) hw.1.1))) := by
  classical
  let hclosed := hC.closed (restrictedOperation_idempotent (A.closed x) hw.1.1)
  refine ⟨A.restrictCoordinate_subset x C hclosed, ?_⟩
  intro y hy
  refine ⟨(hno y hy).1, (hno y hy).2, ?_⟩
  by_cases hyx : y = x
  · subst y
    rw [A.relative_restrictCoordinate_self]
    exact hC
  · rw [A.relative_restrictCoordinate_other x y C hclosed hyx]
    exact .univ

end ImpDichotomy.CSP.ScopedInstance.ClosedDomains

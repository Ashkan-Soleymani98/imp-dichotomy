import ImpDichotomy.CSP.LinearBinaryProjections
import ImpDichotomy.CSP.NonemptyStructuralProjections
import ImpDichotomy.CSP.LinearClassPresentation

/-!
# Projection of actual linear domain restrictions

Map every coordinate to its actual linear-kernel quotient and retain the
displayed original coordinate. The right projection is a nonempty linear
subalgebra. Its actual binary relation gives a linear quotient on the
displayed coordinate, so restricting the quotient values has a linear
inverse image. Existential coordinates need not be onto their ambient
domains. This proves the nonempty form of source 7.24.1.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i,Fintype (A i)] {r : ℕ}

theorem linear_restrictedCoordinateImage_of_nonempty
    (w : ∀ i, (Fin r → A i) → A i) (hr : 2 ≤ r)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i,Set (A i)) (hC : ∀ i,IsLinearSubuniverse (w i) (C i))
    (hne : ∃ row ∈ R,∀ i,row i ∈ C i) (root : I)
    (honto : ∀ a : A root,∃ row ∈ R,row root=a)
    (hno : NoProperBinaryAbsorber (w root)) :
    IsLinearSubuniverse (w root) (restrictedCoordinateImage R C root) := by
  classical
  obtain ⟨row₀,hrow₀,_⟩ := hne
  letI (i : I) : Nonempty (A i) := ⟨row₀ i⟩
  let c (i : I) := linearKernel (w i)
  let Q (i : I) := Quotient (c i).setoid
  letI (i : I) : Fintype (Q i) := Fintype.ofFinite _
  let vq (i : I) : (Fin r → Q i) → Q i := (c i).quotientOperation
  let q : OperationHom (Relations.productOperation w) (Relations.productOperation vq) := {
    toFun := fun row i => (c i).quotientHom (row i)
    map_operation := by
      intro args
      funext i
      exact (c i).quotientHom.map_operation (fun j => args j i)
  }
  let Z : Set (∀ i,Q i) := q '' R
  have hZ : IsSubuniverse (Relations.productOperation vq) Z := q.image_isSubuniverse hR
  have hZne : Z.Nonempty := ⟨q row₀,row₀,hrow₀,rfl⟩
  let vz := restrictedOperation hZ
  have hvq : IsLinear (Relations.productOperation vq) :=
    IsLinear.finite_product vq (fun i => linearKernel_quotient_isLinear (w := w i) hr)
  have hvz : IsLinear vz := hvq.restrict_of_nonempty hZ hZne hr
  letI : Fintype Z := Fintype.ofFinite _
  let T : Set (A root × Z) := {p | ∃ row ∈ R,row root=p.1 ∧ q row=p.2.val}
  have hT : CompatibleRelation (w root) vz T := by
    intro a b hab
    choose rows hrows hroot hq using hab
    refine ⟨Relations.productOperation w rows,hR rows hrows,?_,?_⟩
    · exact congrArg (w root) (funext hroot)
    · change q (Relations.productOperation w rows) =
        Relations.productOperation vq (fun j => (b j).val)
      rw [q.map_operation]
      exact congrArg (Relations.productOperation vq) (funext hq)
  have hsub : IsSubdirect T := by
    constructor
    · intro a
      obtain ⟨row,hrow,hr⟩ := honto a
      exact ⟨⟨q row,row,hrow,rfl⟩,row,hrow,hr,rfl⟩
    · intro z
      obtain ⟨row,hrow,hq⟩ := z.property
      exact ⟨row root,row,hrow,rfl,hq⟩
  let B : Set Z := {z | ∀ i,z.val i ∈ (c i).quotientHom '' C i}
  have hB : IsSubuniverse vz B := by
    intro args hargs i
    exact ((c i).quotientHom.image_isSubuniverse (hC i).1)
      (fun j => (args j).val i) (fun j => hargs j i)
  have hlin := linear_binary_left_projection hr hvz hno hT hsub B hB
  have heq : {a : A root | ∃ z ∈ B,(a,z) ∈ T} = restrictedCoordinateImage R C root := by
    ext a
    constructor
    · rintro ⟨z,hz,row,hrow,hroot,hq⟩
      refine ⟨row,hrow,?_,hroot⟩
      intro i
      apply ((hC i).mem_iff_quotient_image (row i)).mpr
      change q row i ∈ (c i).quotientHom '' C i
      rw [hq]
      exact hz i
    · rintro ⟨row,hrow,hrowC,hroot⟩
      refine ⟨⟨q row,row,hrow,rfl⟩,?_,row,hrow,hroot,rfl⟩
      intro i
      exact ⟨row i,hrowC i,rfl⟩
  exact heq ▸ hlin

theorem minimal_linear_restrictedCoordinateImage
    (w : ∀ i, (Fin r → A i) → A i) (hr : 2 ≤ r)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i,Set (A i)) (hC : ∀ i,IsLinearSubuniverse (w i) (C i))
    (hne : ∃ row ∈ R,∀ i,row i ∈ C i) (root : I)
    (honto : ∀ a : A root,∃ row ∈ R,row root=a)
    (hno : NoProperBinaryAbsorber (w root))
    (hmin : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w root)) (C root)) :
    restrictedCoordinateImage R C root = C root :=
  hmin.2.2 _ (restrictedCoordinateImage_nonempty hne root)
    (restrictedCoordinateImage_subset R C root)
    (linear_restrictedCoordinateImage_of_nonempty w hr hR C hC hne root honto hno)

end ImpDichotomy.CSP.AlgebraicReductions

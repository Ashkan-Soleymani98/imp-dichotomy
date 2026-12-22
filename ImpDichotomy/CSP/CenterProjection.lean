import ImpDichotomy.CSP.CenterTransport

/-!
# Projection of a nonempty central restriction

This is the nonempty subdirect form of Zhuk Corollary 7.6.2. All coordinate
algebras are actual subuniverses of the common basic operation. Pull each
center back to the actual relation algebra, intersect those centers using
the given common witness, and take the surjective coordinate image. The
nonemptiness hypothesis is explicit; proving it for the central next
reduction is the separate essential-relation argument of Theorem 9.2.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I : Type} [Fintype I] {r : ℕ} {w : (Fin r → D) → D}

/-- Finite intersections preserve centers whenever their actual
intersection is nonempty. -/
theorem IsCenter.finite_intersection [Nonempty D]
    (hw : IsSpecialWeakNearUnanimity w) (C : I → Set D)
    (hC : ∀ i, IsCenter w (C i)) (hne : (⋂ i, C i).Nonempty) :
    IsCenter w (⋂ i, C i) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  have hall (S : Finset I) : IsCenter w {a | ∀ i ∈ S, a ∈ C i} := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Set.setOf_true] using univ_isCenter hw
    | @insert i S hi ih =>
        have hne : ((C i) ∩ {a | ∀ j ∈ S, a ∈ C j}).Nonempty :=
          ⟨a₀, Set.mem_iInter.mp ha₀ i, fun j _ => Set.mem_iInter.mp ha₀ j⟩
        simpa only [Finset.mem_insert, forall_eq_or_imp] using
          (hC i).inter_of_nonempty ih hne
  simpa only [Finset.mem_univ, forall_const, Set.setOf_forall, Set.setOf_mem_eq] using
    hall Finset.univ

theorem center_coordinate_projection_of_nonempty
    (hw : IsSpecialWeakNearUnanimity w)
    (A B : I → Set D) (hA : ∀ i, IsSubuniverse w (A i))
    (hB : ∀ i, IsCenter (restrictedOperation (hA i)) {a : A i | a.val ∈ B i})
    (R : Set (I → D)) (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ a ∈ R, ∀ i, a i ∈ A i)
    (hsub : ∀ i, ∀ a ∈ A i, ∃ b ∈ R, b i = a)
    (hne : ∃ a ∈ R, ∀ i, a i ∈ B i) (root : I) :
    IsCenter (restrictedOperation (hA root))
      {a : A root | ∃ b ∈ R, b root = a.val ∧ ∀ i, b i ∈ B i} := by
  classical
  obtain ⟨a₀, ha₀R, ha₀B⟩ := hne
  letI : Nonempty R := ⟨⟨a₀, ha₀R⟩⟩
  let v := restrictedOperation hR
  have hv : IsSpecialWeakNearUnanimity v :=
    restrictedOperation_isSpecialWeakNearUnanimity hR (powerOperation_isSpecialWeakNearUnanimity hw)
  let projection (i : I) : OperationHom v (restrictedOperation (hA i)) := {
    toFun := fun a => ⟨a.val i, hRin a.val a.property i⟩
    map_operation := fun _ => Subtype.ext rfl
  }
  have hsurj (i : I) : Function.Surjective (projection i) := by
    intro a
    obtain ⟨b, hb, heq⟩ := hsub i a.val a.property
    exact ⟨⟨b, hb⟩, Subtype.ext heq⟩
  let C : I → Set R := fun i => {a : R | a.val i ∈ B i}
  have hC (i : I) : IsCenter v (C i) :=
    (hB i).preimage (projection i) (hsurj i) hv
  have hCne : (⋂ i, C i).Nonempty :=
    ⟨⟨a₀, ha₀R⟩, Set.mem_iInter.mpr ha₀B⟩
  have hcenter : IsCenter v (⋂ i, C i) :=
    IsCenter.finite_intersection hv C hC hCne
  have himage := hcenter.image_of_nonempty (projection root) (hsurj root) hCne
  convert himage using 1
  ext a
  constructor
  · rintro ⟨b, hb, hbr, hbB⟩
    exact ⟨⟨b, hb⟩, Set.mem_iInter.mpr hbB, Subtype.ext hbr⟩
  · rintro ⟨b, hb, hba⟩
    exact ⟨b.val, b.property, congrArg Subtype.val hba, Set.mem_iInter.mp hb⟩

end ImpDichotomy.CSP.AlgebraicReductions

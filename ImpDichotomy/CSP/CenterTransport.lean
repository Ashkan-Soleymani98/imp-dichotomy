import ImpDichotomy.CSP.CenterConstructions

/-!
# Nonempty center restriction and homomorphic images

These are the concrete finite-partner constructions behind the nonempty
instances of Zhuk Lemma 7.6. For a homomorphic image, the new partner is
`B^B`. Its coordinates range over every element of the original finite
partner `B`, so the identity tuple forces one original preimage to lie
in the center. Nonemptiness is stated explicitly because the center
witness definition here requires a subdirect relation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem univ_isCenter [Nonempty D] {w : (Fin r → D) → D}
    (hw : IsSpecialWeakNearUnanimity w) : IsCenter w Set.univ := by
  let v : (Fin r → Unit) → Unit := fun _ => ()
  have hv : IsSpecialWeakNearUnanimity v := by
    exact ⟨⟨fun _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩
  have hno : NoProperBinaryAbsorber v := by
    intro B hB _
    obtain ⟨b, hb⟩ := hB
    apply Set.eq_univ_of_forall
    intro a
    exact (Subsingleton.elim b a) ▸ hb
  refine ⟨hw, ⟨{
    carrier := Unit
    finite := inferInstance
    operation := v
    special := hv
    relation := Set.univ
    compatible := fun _ _ _ => trivial
    subdirect := ⟨fun _ => ⟨(), trivial⟩,
      fun _ => ⟨Classical.arbitrary D, trivial⟩⟩
    no_binary_absorber := hno
    center_eq := ?_
  }⟩⟩
  ext a
  simp

theorem IsCenter.restrict_of_nonempty {w : (Fin r → D) → D} {C A : Set D}
    (hC : IsCenter w C) (hA : IsSubuniverse w A) (hne : (A ∩ C).Nonempty) :
    IsCenter (restrictedOperation hA) {a : A | a.val ∈ C} := by
  obtain ⟨hspecial, ⟨witness⟩⟩ := hC
  obtain ⟨a₀, ha₀A, ha₀C⟩ := hne
  refine ⟨restrictedOperation_isSpecialWeakNearUnanimity hA hspecial, ⟨{
    carrier := witness.carrier
    finite := witness.finite
    operation := witness.operation
    special := witness.special
    relation := {p | (p.1.val, p.2) ∈ witness.relation}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := witness.no_binary_absorber
    center_eq := ?_
  }⟩⟩
  · intro a b hab
    exact witness.compatible (fun i => (a i).val) b hab
  · constructor
    · intro a
      exact witness.subdirect.1 a.val
    · intro b
      exact ⟨⟨a₀, ha₀A⟩, (witness.mem_iff a₀).mp ha₀C b⟩
  · ext a
    exact witness.mem_iff a.val

/-- A surjective homomorphism sends a nonempty center to an actual center.
The new universal block enumerates the entire original partner. -/
theorem IsCenter.image_of_nonempty
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    {C : Set D} (hC : IsCenter wD C) (hne : C.Nonempty) :
    IsCenter wE (h '' C) := by
  classical
  obtain ⟨hspecial, ⟨witness⟩⟩ := hC
  obtain ⟨a₀, ha₀⟩ := hne
  letI : Fintype witness.carrier := witness.finite
  refine ⟨h.specialWnu_of_surjective hsurj hspecial, ⟨{
    carrier := witness.carrier → witness.carrier
    finite := inferInstance
    operation := powerOperation witness.operation
    special := powerOperation_isSpecialWeakNearUnanimity witness.special
    relation := {p | ∃ d : D, h d = p.1 ∧ ∀ j, (d, p.2 j) ∈ witness.relation}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := witness.no_binary_absorber.power witness.special.1.1
    center_eq := ?_
  }⟩⟩
  · intro a b hab
    choose d hd hrel using hab
    refine ⟨wD d, ?_, ?_⟩
    · rw [h.map_operation]
      exact congrArg wE (funext hd)
    · intro j
      exact witness.compatible d (fun i => b i j) (fun i => hrel i j)
  · constructor
    · intro e
      obtain ⟨d, hd⟩ := hsurj e
      obtain ⟨b, hb⟩ := witness.subdirect.1 d
      exact ⟨fun _ => b, d, hd, fun _ => hb⟩
    · intro b
      exact ⟨h a₀, a₀, rfl, fun j => (witness.mem_iff a₀).mp ha₀ (b j)⟩
  · ext e
    constructor
    · rintro ⟨d, hd, rfl⟩ b
      exact ⟨d, rfl, fun j => (witness.mem_iff d).mp hd (b j)⟩
    · intro he
      obtain ⟨d, hd, hrel⟩ := he id
      exact ⟨d, (witness.mem_iff d).mpr hrel, hd⟩

end ImpDichotomy.CSP.AlgebraicReductions

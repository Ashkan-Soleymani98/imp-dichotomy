import ImpDichotomy.Algebra.LinearClosure

/-! # Actual finite products and embedded nonempty subalgebras of linear algebras -/

namespace ImpDichotomy.Algebra

variable {D E : Type} {r : ℕ}

theorem IsLinear.finite_product {I : Type} [Fintype I] {A : I → Type}
    (w : ∀ i, (Fin r → A i) → A i) (hlinear : ∀ i, IsLinear (w i)) :
    IsLinear (fun (args : Fin r → ∀ i, A i) i => w i (fun q => args q i)) := by
  classical
  let W (i : I) : LinearWitness (w i) := Classical.choice (hlinear i).2
  let J := (i : I) × Fin (W i).dimension
  let code : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let flatten : (∀ i, A i) ≃ (∀ j : J, ZMod ((W j.1).prime j.2)) := {
    toFun := fun row j => (W j.1).equiv (row j.1) j.2
    invFun := fun row i => (W i).equiv.symm (fun j => row ⟨i, j⟩)
    left_inv := by
      intro row
      funext i
      exact (W i).equiv.symm_apply_apply (row i)
    right_inv := by
      intro row
      funext j
      exact congrFun ((W j.1).equiv.apply_symm_apply (fun q => row ⟨j.1, q⟩)) j.2
  }
  let reindex := Equiv.piCongrLeft' (fun j : J => ZMod ((W j.1).prime j.2)) code
  refine ⟨?_, ⟨{
    dimension := Fintype.card J
    prime := fun j => (W (code.symm j).1).prime (code.symm j).2
    isPrime := fun j => (W (code.symm j).1).isPrime (code.symm j).2
    equiv := flatten.trans reindex
    map_operation := ?_
  }⟩⟩
  · intro row
    funext i
    exact (hlinear i).1 (row i)
  · intro args
    funext j
    exact congrFun ((W (code.symm j).1).map_operation (fun q => args q (code.symm j).1))
      (code.symm j).2

theorem IsLinear.of_injective_hom [Finite E] [Nonempty D]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (hlinear : IsLinear wE)
    (f : OperationHom wD wE) (hinj : Function.Injective f) (hr : 2 ≤ r) : IsLinear wD := by
  let R := f '' Set.univ
  have hR : IsSubuniverse wE R := f.image_isSubuniverse (isSubuniverse_univ wD)
  have hne : R.Nonempty := Set.univ_nonempty.image f
  have hlinearR := hlinear.restrict_of_nonempty hR hne hr
  let g : OperationHom wD (restrictedOperation hR) := {
    toFun := fun d => ⟨f d, d, Set.mem_univ d, rfl⟩
    map_operation := fun args => Subtype.ext (f.map_operation args)
  }
  have hbij : Function.Bijective g := by
    constructor
    · intro a b hab
      exact hinj (congrArg Subtype.val hab)
    · rintro ⟨b, a, _, rfl⟩
      exact ⟨a, rfl⟩
  exact hlinearR.homomorphic_image (g.inverseOfBijective hbij)
    (g.inverseOfBijective_surjective hbij) hr

end ImpDichotomy.Algebra

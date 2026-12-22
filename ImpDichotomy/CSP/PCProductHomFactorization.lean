import ImpDichotomy.CSP.PCProductHomObstruction

/-! # PC quotients of two-factor products

An actual surjective operation homomorphism from a product of two
obstruction-free special WNU algebras to a nontrivial PC obstruction-free
algebra factors through one projection. This is the homomorphism form of
Zhuk Lemma 7.16. Both projected graph relations are actual compatible
subdirect relations; the full/full alternative is excluded by the checked
ternary-relation argument.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCProductMaps

open Algebra

variable {A B K : Type} {r : ℕ}

def fixedRightHom {u : (Fin r → A) → A} {v : (Fin r → B) → B} {w : (Fin r → K) → K}
    (f : OperationHom (Algebra.productOperation u v) w) (hv : IsIdempotent v) (b : B) :
    OperationHom u w where
  toFun a := f (a,b)
  map_operation := by
    intro args
    simpa only [Algebra.productOperation,hv b] using f.map_operation (fun i => (args i,b))

theorem factor_product_hom [Fintype A] [Fintype B] [Fintype K] [Nontrivial K]
    {u : (Fin r → A) → A} {v : (Fin r → B) → B} {w : (Fin r → K) → K}
    (hu : IsSpecialWeakNearUnanimity u) (hv : IsSpecialWeakNearUnanimity v)
    (hw : IsSpecialWeakNearUnanimity w)
    (hnoA : NoProperBinaryAbsorber u) (hncA : NoProperCenter u)
    (hncB : NoProperCenter v)
    (hpc : PolynomiallyComplete w) (hnoK : NoProperBinaryAbsorber w) (hncK : NoProperCenter w)
    (f : OperationHom (Algebra.productOperation u v) w) (hsurj : Function.Surjective f) :
    (∃ g : OperationHom u w, Function.Surjective g ∧ ∀ a b, f (a,b) = g a) ∨
    (∃ g : OperationHom v w, Function.Surjective g ∧ ∀ a b, f (a,b) = g b) := by
  classical
  obtain ⟨⟨a₀,b₀⟩,_⟩ := hsurj (Classical.arbitrary K)
  letI : Nonempty A := ⟨a₀⟩
  let RA : Set (A × K) := {p | ∃ b, f (p.1,b) = p.2}
  let RB : Set (B × K) := {p | ∃ a, f (a,p.1) = p.2}
  have hRA : CompatibleRelation u w RA := by
    intro a k hak
    choose b hb using hak
    refine ⟨v b,?_⟩
    change f (Algebra.productOperation u v (fun i => (a i,b i))) = w k
    rw [f.map_operation]
    exact congrArg w (funext hb)
  have hRB : CompatibleRelation v w RB := by
    intro b k hbk
    choose a ha using hbk
    refine ⟨u a,?_⟩
    change f (Algebra.productOperation u v (fun i => (a i,b i))) = w k
    rw [f.map_operation]
    exact congrArg w (funext ha)
  have hsdA : IsSubdirect RA := by
    constructor
    · intro a; exact ⟨f (a,b₀),b₀,rfl⟩
    · intro k; obtain ⟨⟨a,b⟩,h⟩ := hsurj k; exact ⟨a,b,h⟩
  have hsdB : IsSubdirect RB := by
    constructor
    · intro b; exact ⟨f (a₀,b),a₀,rfl⟩
    · intro k; obtain ⟨⟨a,b⟩,h⟩ := hsurj k; exact ⟨b,a,h⟩
  rcases pc_right_subdirect_functional_or_full hu hw hpc hnoK hncA hRA hsdA with hfunA | hfullA
  · left
    let g := fixedRightHom f hv.1.1 b₀
    have hfactor : ∀ a b, f (a,b) = g a := by
      intro a b
      exact (hfunA a).unique ⟨b,rfl⟩ ⟨b₀,rfl⟩
    refine ⟨g,?_,hfactor⟩
    intro k
    obtain ⟨⟨a,b⟩,h⟩ := hsurj k
    exact ⟨a,(hfactor a b).symm.trans h⟩
  · rcases pc_right_subdirect_functional_or_full hv hw hpc hnoK hncB hRB hsdB with hfunB | hfullB
    · right
      let g := fixedLeftHom f hu.1.1 a₀
      have hfactor : ∀ a b, f (a,b) = g b := by
        intro a b
        exact (hfunB b).unique ⟨a,rfl⟩ ⟨a₀,rfl⟩
      refine ⟨g,?_,hfactor⟩
      intro k
      obtain ⟨⟨a,b⟩,h⟩ := hsurj k
      exact ⟨b,(hfactor a b).symm.trans h⟩
    · exfalso
      apply false_of_full_product_hom_slices hu hw hnoA hncA hpc hnoK hncK f
      · intro a k
        exact (show (a,k) ∈ RA from hfullA.symm ▸ Set.mem_univ _)
      · intro b k
        exact (show (b,k) ∈ RB from hfullB.symm ▸ Set.mem_univ _)

end ImpDichotomy.CSP.AlgebraicReductions.PCProductMaps

import ImpDichotomy.CSP.CorePointedPermutations

/-!
# Actual key-tuple images and inverse preserving vectors

Finite bijective preserving vectors have preserving inverses. Key tuples
therefore reflect along them. On the proved minimum retract, a preserver
mapping a non-key tuple to a key tuple must map every key tuple inside
the relation. These are the elementary image and core implications used
in arXiv:1501.04597v2, Lemmas 5.4 and 7.2(6).
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

variable {I : Type} {A : I → Type} {R : Set (∀ i,A i)}

theorem keyTuple_image {α : ∀ i,A i} (hα : IsKeyTuple R α)
    {f : UnaryVector A} (hf : PreservesVector R f) (hout : applyVector f α ∉ R) :
    IsKeyTuple R (applyVector f α) := by
  refine ⟨hout,?_⟩
  intro a ha
  obtain ⟨g,hg,hga⟩ := hα.2 a ha
  refine ⟨fun i x => f i (g i x),fun b hb => hf _ (hg b hb),?_⟩
  exact congrArg (applyVector f) hga

theorem exists_inverse_preserver [Finite I] [∀ i,Finite (A i)] [DecidableEq I]
    (base : ∀ i,A i) {f : UnaryVector A} (hf : PreservesVector R f)
    (hbij : Function.Bijective (applyVector f)) :
    ∃ g : UnaryVector A,PreservesVector R g ∧
      (∀ a,applyVector g (applyVector f a)=a) ∧
      ∀ a,applyVector f (applyVector g a)=a := by
  classical
  let e (i : I) := Equiv.ofBijective (f i) (coordinate_bijective_of_vector_bijective base hbij i)
  let g : UnaryVector A := fun i => (e i).symm
  have hleft (a : ∀ i,A i) : applyVector g (applyVector f a)=a := by
    funext i
    exact (e i).symm_apply_apply (a i)
  have hright (a : ∀ i,A i) : applyVector f (applyVector g a)=a := by
    funext i
    exact (e i).apply_symm_apply (a i)
  refine ⟨g,?_,hleft,hright⟩
  let fR : R → R := fun a => ⟨applyVector f a.val,hf a.val a.property⟩
  have hfinj : Function.Injective fR := by
    intro a b hab
    exact Subtype.ext (hbij.1 (congrArg Subtype.val hab))
  have hfsurj := Finite.surjective_of_injective hfinj
  intro a ha
  obtain ⟨b,hb⟩ := hfsurj ⟨a,ha⟩
  have heq : applyVector f b.val=a := congrArg Subtype.val hb
  have hga : applyVector g a=b.val := by rw [← heq,hleft]
  exact hga.symm ▸ b.property

theorem keyTuple_reflects_bijective [Finite I] [∀ i,Finite (A i)] [DecidableEq I]
    (base : ∀ i,A i) {f : UnaryVector A} (hf : PreservesVector R f)
    (hbij : Function.Bijective (applyVector f)) {β : ∀ i,A i}
    (hβ : IsKeyTuple R (applyVector f β)) : IsKeyTuple R β := by
  obtain ⟨g,hg,hleft,_⟩ := exists_inverse_preserver base hf hbij
  refine ⟨fun h => hβ.1 (hf _ h),?_⟩
  intro a ha
  have hfa : applyVector f a ∉ R := by
    intro h
    have hga := hg _ h
    rw [hleft] at hga
    exact ha hga
  obtain ⟨h,hh,heq⟩ := hβ.2 _ hfa
  refine ⟨fun i x => g i (h i (f i x)),fun b hb => hg _ (hh _ (hf b hb)),?_⟩
  change applyVector g (applyVector h (applyVector f a))=β
  rw [heq,hleft]

theorem nonkey_to_key_maps_keys_inside [Finite I] [∀ i,Finite (A i)] [DecidableEq I]
    {α : ∀ i,A i} (C : VectorRetraction R α) (hα : IsKeyTuple R α)
    {β : ∀ i,Carrier C i} (hβ : ¬IsKeyTuple (relation C) β)
    {f : UnaryVector (fun i => ↥(Carrier C i))} (hf : PreservesVector (relation C) f)
    (himage : IsKeyTuple (relation C) (applyVector f β))
    {γ : ∀ i,Carrier C i} (hγ : IsKeyTuple (relation C) γ) : applyVector f γ ∈ relation C := by
  by_contra hout
  have hbij := arbitrary_key_preserver_bijective C hα hγ hf hout
  exact hβ (keyTuple_reflects_bijective (project C α) hf hbij himage)

end ImpDichotomy.CSP.Relations.KeyRetracts

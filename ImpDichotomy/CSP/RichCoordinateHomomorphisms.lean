import ImpDichotomy.CSP.CoreRichBlocks

/-!
# Actual homomorphisms between heterogeneous rich coordinates

Fixing the remaining coordinates gives a binary section of the actual
rich relation. Unique completion makes this section the graph of a
bijection. Compatibility and idempotence make that bijection an actual
homomorphism. These maps identify all coordinate operations with one
reference operation before applying the proved homogeneous affine theorem.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {R : Set (∀ i,A i)}

theorem StronglyRich.unique_completion (hR : StronglyRich R) (i : I)
    {a b : ∀ i,A i} (ha : a ∈ R) (hb : b ∈ R) (hab : ∀ j,j≠i → a j=b j) : a i=b i := by
  have hai : Function.update a i (a i) ∈ R := by rw [Function.update_eq_self]; exact ha
  have hbi : Function.update a i (b i)=b := by
    funext j
    by_cases hji : j=i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hji _ _).trans (hab j hji)
  exact (hR a i).unique hai (hbi.symm ▸ hb)

noncomputable def completion (hR : StronglyRich R) (a : ∀ i,A i) (i : I) : A i :=
  Classical.choose (hR a i)

theorem completion_mem (hR : StronglyRich R) (a : ∀ i,A i) (i : I) :
    Function.update a i (completion hR a i) ∈ R := (Classical.choose_spec (hR a i)).1

noncomputable def richCoordinateMap (hR : StronglyRich R) (base : ∀ i,A i) (ref i : I) : A i → A ref :=
  fun a => completion hR (Function.update base i a) ref

theorem richCoordinateMap_graph (hR : StronglyRich R) (base : ∀ i,A i) (ref i : I) (a : A i) :
    Function.update (Function.update base i a) ref (richCoordinateMap hR base ref i a) ∈ R :=
  completion_mem hR _ ref

theorem richCoordinateMap_injective (hR : StronglyRich R) (base : ∀ i,A i)
    (ref i : I) (hir : i≠ref) : Function.Injective (richCoordinateMap hR base ref i) := by
  intro a b hab
  have h := hR.unique_completion i (richCoordinateMap_graph hR base ref i a)
    (richCoordinateMap_graph hR base ref i b) (fun j hji => by
      by_cases hjr : j=ref
      · subst j
        simpa only [Function.update_self] using hab
      · simp only [Function.update_of_ne hjr,Function.update_of_ne hji])
  simpa only [Function.update_of_ne hir,Function.update_self] using h

theorem richCoordinateMap_surjective (hR : StronglyRich R) (base : ∀ i,A i)
    (ref i : I) (hir : i≠ref) : Function.Surjective (richCoordinateMap hR base ref i) := by
  intro b
  let a := completion hR (Function.update base ref b) i
  have ha := completion_mem hR (Function.update base ref b) i
  have h := hR.unique_completion ref (richCoordinateMap_graph hR base ref i a) ha (fun j hjr => by
    by_cases hji : j=i
    · subst j
      simp only [Function.update_of_ne hir,Function.update_self]
      rfl
    · simp only [Function.update_of_ne hjr,Function.update_of_ne hji])
  exact ⟨a,by simpa only [Function.update_of_ne (Ne.symm hir),Function.update_self] using h⟩

theorem richCoordinateMap_hom {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref i : I) (hir : i≠ref)
    (values : Fin k → A i) :
    richCoordinateMap hR base ref i (w i values)=
      w ref (fun j => richCoordinateMap hR base ref i (values j)) := by
  let rows : Fin k → ∀ i,A i := fun j =>
    Function.update (Function.update base i (values j)) ref (richCoordinateMap hR base ref i (values j))
  have hrows : productOperation w rows ∈ R := hclosed rows (fun j => richCoordinateMap_graph hR base ref i (values j))
  have htarget : Function.update (Function.update base i (w i values)) ref
      (w ref (fun j => richCoordinateMap hR base ref i (values j)))=productOperation w rows := by
    funext z
    by_cases hzr : z=ref
    · subst z
      simp only [rows,Function.update_self,productOperation]
    · by_cases hzi : z=i
      · subst z
        simp only [rows,Function.update_of_ne hir,Function.update_self,productOperation]
      · simp only [rows,Function.update_of_ne hzr,Function.update_of_ne hzi,productOperation]
        exact (hw z (base z)).symm
  have htargetR := htarget.symm ▸ hrows
  have h := hR.unique_completion ref (richCoordinateMap_graph hR base ref i (w i values)) htargetR
    (fun z hzr => by simp only [Function.update_of_ne hzr])
  simpa only [Function.update_self] using h

noncomputable def richCoordinateHom {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref i : I) : OperationHom (w i) (w ref) := by
  by_cases hir : i=ref
  · subst i
    exact ⟨id,fun _ => rfl⟩
  · exact ⟨richCoordinateMap hR base ref i,richCoordinateMap_hom w hR hclosed hw base ref i hir⟩

theorem richCoordinateHom_bijective {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref i : I) :
    Function.Bijective (richCoordinateHom w hR hclosed hw base ref i) := by
  unfold richCoordinateHom
  split_ifs with hir
  · subst i
    exact Function.bijective_id
  · exact ⟨richCoordinateMap_injective hR base ref i hir,richCoordinateMap_surjective hR base ref i hir⟩

end ImpDichotomy.CSP.Relations.CoordinateBlocks

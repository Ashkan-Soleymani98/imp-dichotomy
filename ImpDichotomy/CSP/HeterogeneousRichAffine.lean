import ImpDichotomy.CSP.RichCoordinateHomomorphisms
import ImpDichotomy.Algebra.StronglyRichWNU

/-!
# Affine coordinates for actual heterogeneous strongly-rich relations

Binary sections of the relation provide actual bijective homomorphisms
to one reference carrier. Their coordinatewise equivalence transports the
relation to a homogeneous strongly-rich relation preserved by the genuine
reference WNU. The proved homogeneous theorem then supplies the actual
finite abelian group and affine coordinate equivalences.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra
open scoped BigOperators

variable {I : Type} {A B : I → Type} [DecidableEq I]

theorem piEquiv_update (e : ∀ i,A i ≃ B i) (a : ∀ i,A i) (i : I) (b : A i) :
    Equiv.piCongrRight e (Function.update a i b)=Function.update (Equiv.piCongrRight e a) i (e i b) := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [Equiv.piCongrRight_apply,Pi.map_apply,Function.update_self]
  · simp only [Equiv.piCongrRight_apply,Pi.map_apply,Function.update_of_ne hji]

theorem stronglyRich_preimage_piEquiv {R : Set (∀ i,A i)} (hR : StronglyRich R)
    (e : ∀ i,A i ≃ B i) : StronglyRich ((Equiv.piCongrRight e).symm ⁻¹' R) := by
  intro a i
  obtain ⟨b,hb,huniq⟩ := hR ((Equiv.piCongrRight e).symm a) i
  have hinv (c : B i) : (Equiv.piCongrRight e).symm (Function.update a i c)=
      Function.update ((Equiv.piCongrRight e).symm a) i ((e i).symm c) :=
    piEquiv_update (fun i => (e i).symm) a i c
  refine ⟨e i b,?_,?_⟩
  · change (Equiv.piCongrRight e).symm (Function.update a i (e i b)) ∈ R
    rw [hinv,(e i).symm_apply_apply]
    exact hb
  · intro c hc
    change (Equiv.piCongrRight e).symm (Function.update a i c) ∈ R at hc
    rw [hinv] at hc
    have h := congrArg (e i) (huniq _ hc)
    simpa only [(e i).apply_symm_apply] using h

variable {k : ℕ} {R : Set (∀ i,A i)}

noncomputable def richCoordinateEquiv (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref i : I) : A i ≃ A ref :=
  Equiv.ofBijective (richCoordinateHom w hR hclosed hw base ref i)
    (richCoordinateHom_bijective w hR hclosed hw base ref i)

noncomputable def homogenizingEquiv (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref : I) : (∀ i,A i) ≃ (I → A ref) :=
  Equiv.piCongrRight (richCoordinateEquiv w hR hclosed hw base ref)

def homogeneousRelation (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref : I) : Set (I → A ref) :=
  (homogenizingEquiv w hR hclosed hw base ref).symm ⁻¹' R

theorem homogeneousRelation_stronglyRich (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref : I) :
    StronglyRich (homogeneousRelation w hR hclosed hw base ref) :=
  stronglyRich_preimage_piEquiv hR (richCoordinateEquiv w hR hclosed hw base ref)

theorem homogenizingEquiv_operation (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref : I) (rows : Fin k → ∀ i,A i) :
    homogenizingEquiv w hR hclosed hw base ref (productOperation w rows)=
      powerOperation (w ref) (fun j => homogenizingEquiv w hR hclosed hw base ref (rows j)) := by
  funext i
  exact (richCoordinateHom w hR hclosed hw base ref i).map_operation (fun j => rows j i)

theorem homogeneousRelation_closed (w : ∀ i,(Fin k → A i) → A i)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (base : ∀ i,A i) (ref : I) :
    IsSubuniverse (powerOperation (w ref)) (homogeneousRelation w hR hclosed hw base ref) := by
  intro rows hrows
  let E := homogenizingEquiv w hR hclosed hw base ref
  have h := hclosed (fun j => E.symm (rows j)) hrows
  have heq := homogenizingEquiv_operation w hR hclosed hw base ref (fun j => E.symm (rows j))
  have heq' : E (productOperation w (fun j => E.symm (rows j)))=powerOperation (w ref) rows := by
    change E (productOperation w (fun j => E.symm (rows j)))=
      powerOperation (w ref) (fun j => E (E.symm (rows j))) at heq
    simpa only [E.apply_symm_apply] using heq
  change E.symm (powerOperation (w ref) rows) ∈ R
  rw [← heq',E.symm_apply_apply]
  exact h

theorem heterogeneous_stronglyRich_wnu_affine_representation
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤n)
    (hR : StronglyRich R) (hclosed : IsSubuniverse (productOperation w) R)
    (base : ∀ i,A i) (ref : Fin n) :
    ∃ group : AddCommGroup (A ref),letI := group;
      IsSubuniverse (powerOperation (w ref)) (parallelogramRelation (G := A ref)) ∧
      ∃ coordinate : ∀ i,A i ≃ A ref,∀ a : ∀ i,A i,a ∈ R ↔ (∑ i,coordinate i (a i))=0 := by
  classical
  letI := Fintype.ofFinite (A ref)
  letI : Nonempty (A ref) := ⟨base ref⟩
  let wid := fun i => (hw i).1
  let E := homogenizingEquiv w hR hclosed wid base ref
  let T := homogeneousRelation w hR hclosed wid base ref
  have hrich : OperationClone.StronglyRich T :=
    fun j a => homogeneousRelation_stronglyRich w hR hclosed wid base ref a j
  obtain ⟨group,hpara,c,heq⟩ := OperationClone.stronglyRich_wnu_affine_representation
    (hw ref) hk hn hrich (homogeneousRelation_closed w hR hclosed wid base ref)
  letI := group
  refine ⟨group,hpara,fun i => (richCoordinateEquiv w hR hclosed wid base ref i).trans (c i),?_⟩
  intro a
  have hmem : E a ∈ T ↔ a ∈ R := by
    change E.symm (E a) ∈ R ↔ a ∈ R
    rw [E.symm_apply_apply]
  exact hmem.symm.trans (heq (E a))

end ImpDichotomy.CSP.Relations.CoordinateBlocks

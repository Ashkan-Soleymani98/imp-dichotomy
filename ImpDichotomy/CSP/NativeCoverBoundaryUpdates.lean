import ImpDichotomy.CSP.NativeCoverBoundary

/-! # Actual boundary updates and subdirectness under the native coordinate map -/

namespace ImpDichotomy.CSP.Relations

variable {I J : Type} {A : I → Type} {B : J → Type}

theorem piCongr_update_from [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (φ : ∀ i, A i ≃ B (e i)) (a b : ∀ i,A i) (i : I) :
    e.piCongr φ (Function.update a i (b i)) =
      Function.update (e.piCongr φ a) (e i) (e.piCongr φ b (e i)) := by
  funext j
  obtain ⟨q,rfl⟩ := e.surjective j
  by_cases hq : q=i
  · subst q
    simp only [Equiv.piCongr_apply_apply,Function.update_self]
  · have heq : e q ≠ e i := fun h => hq (e.injective h)
    simp only [Equiv.piCongr_apply_apply,Function.update_of_ne hq,Function.update_of_ne heq]

theorem IsSubdirectRelation.image_piCongr (e : I ≃ J) (φ : ∀ i,A i ≃ B (e i))
    {R : Set (∀ i,A i)} (hR : IsSubdirectRelation R) :
    IsSubdirectRelation ((e.piCongr φ) '' R) := by
  intro j b
  obtain ⟨i,rfl⟩ := e.surjective j
  obtain ⟨a,ha,hai⟩ := hR i ((φ i).symm b)
  refine ⟨e.piCongr φ a,⟨a,ha,rfl⟩,?_⟩
  rw [Equiv.piCongr_apply_apply,hai,Equiv.apply_symm_apply]

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Relations Heterogeneous

variable {D X I : Type} {Γ : Language D} {P : Instance Γ X} {boundary : I → X}

theorem relation_subdirect_of_domainSystem (C : Presentation P boundary) (domains : Domains X D)
    (hsub : IsSubdirectRelation (C.domainSystem domains).Solutions) :
    IsSubdirectRelation (C.relation domains) := by
  intro i b
  let b' : (domains (C.parent (C.free i)) : Set D) := ⟨b.val,by
    rw [C.parent_free i]
    exact b.property⟩
  obtain ⟨t,ht,hti⟩ := hsub (C.free i) b'
  let a : ∀ j,(domains (boundary j) : Set D) := fun j => ⟨(t (C.free j)).val,by
    rw [←C.parent_free j]
    exact (t (C.free j)).property⟩
  refine ⟨a,⟨fun z => (t z).val,(C.domainSystem_solution_iff domains t).mp ht,
    fun z => (t z).property,fun _ => rfl⟩,?_⟩
  apply Subtype.ext
  exact congrArg (fun z : (domains (C.parent (C.free i)) : Set D) => z.val) hti

namespace FreeCoordinates

variable {C : Presentation P boundary}

theorem nestedValuesEquiv_update_from [DecidableEq I] (E : FreeCoordinates C)
    [DecidableEq E.image] (A B : Domains X D) (hBA : ∀ x,B x ⊆ A x)
    (a b : ∀ i,(B (boundary i) : Set D)) (i : I) :
    E.nestedValuesEquiv A B hBA (Function.update a i (b i)) =
      Function.update (E.nestedValuesEquiv A B hBA a) (E.indices i)
        (E.nestedValuesEquiv A B hBA b (E.indices i)) :=
  piCongr_update_from E.indices _ a b i

theorem nativeBoundary_update_failure [DecidableEq I] (E : FreeCoordinates C)
    [DecidableEq E.image] (A B : Domains X D) (hBA : ∀ x,B x ⊆ A x)
    (a b : ∀ i,(B (boundary i) : Set D)) (i : I)
    (hfail : Function.update a i (b i) ∉ C.relation B) :
    Function.update (E.nestedValuesEquiv A B hBA a) (E.indices i)
      (E.nestedValuesEquiv A B hBA b (E.indices i)) ∉
        LinearTags.reducedBoundary (C.domainSystem A)
          (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image := by
  intro hmem
  apply hfail
  rw [E.relation_eq_nativeBoundary A B hBA]
  change E.nestedValuesEquiv A B hBA (Function.update a i (b i)) ∈
    LinearTags.reducedBoundary (C.domainSystem A)
      (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image
  rwa [E.nestedValuesEquiv_update_from A B hBA a b i]

theorem nativeBoundary_subdirect (E : FreeCoordinates C)
    (A B : Domains X D) (hBA : ∀ x,B x ⊆ A x)
    (hsub : IsSubdirectRelation (C.domainSystem B).Solutions) :
    IsSubdirectRelation (LinearTags.reducedBoundary (C.domainSystem A)
      (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image) := by
  rw [E.nativeBoundary_eq_image A B hBA]
  exact (C.relation_subdirect_of_domainSystem B hsub).image_piCongr E.indices _

end FreeCoordinates
end ImpDichotomy.CSP.OrbitCover.Presentation

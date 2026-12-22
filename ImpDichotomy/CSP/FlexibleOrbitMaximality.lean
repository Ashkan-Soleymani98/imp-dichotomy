import ImpDichotomy.CSP.KeyCoordinateTransport

/-!
# Copied-cover key tuples with arbitrary finite free-variable indices

The given presentation's actual free variables are enumerated by their
finite image.  Their carrier subtypes and relation are reindexed by
explicit equivalences.  Canonical orbit covers are actual presentations
over the original free-variable names.  Inclusion-maximality alone then
proves a key tuple, without assuming a common internal variable type or
an abstract orbit-closure principle.
-/

namespace ImpDichotomy.CSP.OrbitCover

open Algebra Relations

variable {D Y I : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}

namespace Presentation

structure FreeCoordinates (C : Presentation P₀ boundary) where
  image : Finset C.carrier
  indices : I ≃ image
  value_eq : ∀ i, (indices i).val = C.free i

noncomputable def freeCoordinates [Fintype I] (C : Presentation P₀ boundary)
    (hinj : Function.Injective boundary) : FreeCoordinates C := by
  classical
  let B := Finset.univ.image C.free
  have hfree : Function.Injective C.free := by
    intro i j hij
    apply hinj
    exact (C.parent_free i).symm.trans ((congrArg C.parent hij).trans (C.parent_free j))
  let f : I → B := fun i => ⟨C.free i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact hfree (congrArg Subtype.val hij)
    · rintro ⟨x, hx⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨B, Equiv.ofBijective f hf, fun _ => rfl⟩

namespace FreeCoordinates

variable {C : Presentation P₀ boundary}

def fiberEquiv (E : FreeCoordinates C) (domains : Domains Y D) (i : I) :
    ↥(domains (boundary i)) ≃ ↥(domains (C.parent (E.indices i).val)) := by
  have hp : C.parent (E.indices i).val = boundary i :=
    (congrArg C.parent (E.value_eq i)).trans (C.parent_free i)
  exact {
    toFun := fun a => ⟨a.val, by rw [hp]; exact a.property⟩
    invFun := fun a => ⟨a.val, by rw [← hp]; exact a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

noncomputable def valuesEquiv (E : FreeCoordinates C) (domains : Domains Y D) :
    (∀ i, ↥(domains (boundary i))) ≃ BoundaryValues (domains ∘ C.parent) E.image :=
  E.indices.piCongr (E.fiberEquiv domains)

@[simp] theorem valuesEquiv_val (E : FreeCoordinates C) (domains : Domains Y D)
    (a : ∀ i, ↥(domains (boundary i))) (i : I) :
    (E.valuesEquiv domains a (E.indices i)).val = (a i).val := by
  rw [valuesEquiv, Equiv.piCongr_apply_apply]
  rfl

theorem relation_eq_preimage (E : FreeCoordinates C) (domains : Domains Y D) :
    C.relation domains = (E.valuesEquiv domains) ⁻¹'
      boundaryRelation C.problem (domains ∘ C.parent) E.image := by
  ext a
  constructor
  · rintro ⟨ψ, hψ, hdom, hfree⟩
    refine ⟨ψ, hψ, hdom, ?_⟩
    intro x
    obtain ⟨i, rfl⟩ := E.indices.surjective x
    rw [E.valuesEquiv_val, E.value_eq]
    exact hfree i
  · rintro ⟨ψ, hψ, hdom, hfree⟩
    refine ⟨ψ, hψ, hdom, ?_⟩
    intro i
    have h := hfree (E.indices i)
    rwa [E.valuesEquiv_val, E.value_eq] at h

/-- Reindex the free variables of a concrete cover of the given
presentation's actual finite free image.  Constraint copies are untouched. -/
def reindexPresentation (E : FreeCoordinates C)
    (T : Presentation P₀ (fun x : E.image => C.parent x.val)) : Presentation P₀ boundary where
  carrier := T.carrier
  finite := T.finite
  problem := T.problem
  parent := T.parent
  free := fun i => T.free (E.indices i)
  parent_free := fun i => (T.parent_free (E.indices i)).trans
    ((congrArg C.parent (E.value_eq i)).trans (C.parent_free i))
  constraint_parent := T.constraint_parent

theorem reindexPresentation_relation (E : FreeCoordinates C) (domains : Domains Y D)
    (T : Presentation P₀ (fun x : E.image => C.parent x.val)) :
    (E.reindexPresentation T).relation domains = (E.valuesEquiv domains) ⁻¹' T.relation domains := by
  ext a
  constructor
  · rintro ⟨ψ, hψ, hdom, hfree⟩
    refine ⟨ψ, hψ, hdom, ?_⟩
    intro x
    obtain ⟨i, rfl⟩ := E.indices.surjective x
    rw [E.valuesEquiv_val]
    exact hfree i
  · rintro ⟨ψ, hψ, hdom, hfree⟩
    refine ⟨ψ, hψ, hdom, ?_⟩
    intro i
    have h := hfree (E.indices i)
    rwa [E.valuesEquiv_val] at h

end FreeCoordinates

set_option maxHeartbeats 800000 in
/-- The exact source maximal-missing-tuple result for an arbitrary finite
free-index presentation.  All orbit covers are constructed internally. -/
theorem keyTuple_of_inclusion_maximal [Fintype I]
    (C : Presentation P₀ boundary) (domains : Domains Y D) (hinj : Function.Injective boundary)
    (α : ∀ i, ↥(domains (boundary i))) (hα : α ∉ C.relation domains)
    (hmax : ∀ T : Presentation P₀ boundary,
      C.relation domains ⊆ T.relation domains → α ∉ T.relation domains →
        T.relation domains = C.relation domains) :
    IsKeyTuple (C.relation domains) α := by
  classical
  letI : Finite C.carrier := C.finite
  let E := C.freeCoordinates hinj
  have hαB : E.valuesEquiv domains α ∉ boundaryRelation C.problem (domains ∘ C.parent) E.image := by
    intro h
    exact hα ((Eq.to_iff (congrArg (fun R => α ∈ R) (E.relation_eq_preimage domains))).mpr h)
  have hkey : IsKeyTuple (boundaryRelation C.problem (domains ∘ C.parent) E.image)
      (E.valuesEquiv domains α) := by
    apply keyTuple_of_inclusion_maximal_cover C.problem P₀ domains C.parent C.constraint_parent E.image _ hαB
    intro T hsub hnot
    let T' := E.reindexPresentation T
    have hCsub : C.relation domains ⊆ T'.relation domains := by
      intro a ha
      apply (Eq.to_iff (congrArg (fun R => a ∈ R) (E.reindexPresentation_relation domains T))).mpr
      exact hsub ((Eq.to_iff (congrArg (fun R => a ∈ R) (E.relation_eq_preimage domains))).mp ha)
    have hαT' : α ∉ T'.relation domains := by
      intro h
      exact hnot ((Eq.to_iff (congrArg (fun R => α ∈ R) (E.reindexPresentation_relation domains T))).mp h)
    have hsame := hmax T' hCsub hαT'
    ext b
    obtain ⟨a, rfl⟩ := (E.valuesEquiv domains).surjective b
    exact ((Eq.to_iff (congrArg (fun R => a ∈ R) (E.reindexPresentation_relation domains T))).symm.trans
      (Eq.to_iff (congrArg (fun R => a ∈ R) hsame))).trans
        (Eq.to_iff (congrArg (fun R => a ∈ R) (E.relation_eq_preimage domains)))
  have hresult : IsKeyTuple ((E.valuesEquiv domains) ⁻¹'
      boundaryRelation C.problem (domains ∘ C.parent) E.image) α :=
    IsKeyTuple.preimage_piCongr (B := fun x : E.image => ↥(domains (C.parent x.val)))
      E.indices (E.fiberEquiv domains) hkey
  exact (E.relation_eq_preimage domains).symm ▸ hresult

end Presentation
end ImpDichotomy.CSP.OrbitCover

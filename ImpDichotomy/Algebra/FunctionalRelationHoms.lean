import ImpDichotomy.Algebra.Absorption
import ImpDichotomy.Algebra.Homomorphisms

/-!
# Actual homomorphisms defined by compatible functional relations
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {r : ℕ}

noncomputable def functionalRelationHom
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hfun : ∀ a : D, ∃! b : E, (a, b) ∈ R) :
    OperationHom wD wE where
  toFun a := Classical.choose (hfun a)
  map_operation := by
    intro a
    have hpair := hR a (fun i => Classical.choose (hfun (a i)))
      (fun i => (Classical.choose_spec (hfun (a i))).1)
    exact ((Classical.choose_spec (hfun (wD a))).2 _ hpair).symm

theorem functionalRelationHom_mem
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hfun : ∀ a : D, ∃! b : E, (a, b) ∈ R) (a : D) :
    (a, functionalRelationHom hR hfun a) ∈ R := (Classical.choose_spec (hfun a)).1

theorem functionalRelationHom_mem_iff
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hfun : ∀ a : D, ∃! b : E, (a, b) ∈ R) (a : D) (b : E) :
    (a, b) ∈ R ↔ functionalRelationHom hR hfun a = b := by
  constructor
  · exact fun hab => ((Classical.choose_spec (hfun a)).2 _ hab).symm
  · intro heq
    exact heq ▸ functionalRelationHom_mem hR hfun a

theorem functionalRelationHom_surjective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hfun : ∀ a : D, ∃! b : E, (a, b) ∈ R)
    (hsub : IsSubdirect R) : Function.Surjective (functionalRelationHom hR hfun) := by
  intro b
  obtain ⟨a, hab⟩ := hsub.2 b
  exact ⟨a, (functionalRelationHom_mem_iff hR hfun a b).mp hab⟩

end ImpDichotomy.Algebra

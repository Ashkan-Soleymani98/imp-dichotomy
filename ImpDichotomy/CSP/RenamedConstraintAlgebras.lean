import ImpDichotomy.CSP.HeterogeneousRenaming
import ImpDichotomy.CSP.IrreducibleForkCongruences

/-!
# Actual critical tables and least covers under typed variable renaming

The row map is a concrete product of the displayed parent equalities.
It is a bijective operation homomorphism, so criticality and least
compatible strict covers transport to the actual copied constraint.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {U V : Type} {k : ℕ} {u : (Fin k → U) → U} {v : (Fin k → V) → V}

theorem IsMeetIrreducible.preimage_of_bijective {R : Set V}
    (hR : IsMeetIrreducible v R) (f : OperationHom u v) (hf : Function.Bijective f) :
    IsMeetIrreducible u (f ⁻¹' R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rows hrows
    change f (u rows) ∈ R
    rw [f.map_operation]
    exact hR.closed _ hrows
  · intro heq
    apply hR.proper
    apply Set.eq_univ_of_forall
    intro b
    obtain ⟨a, rfl⟩ := hf.2 b
    have ha : a ∈ f ⁻¹' R := heq.symm ▸ Set.mem_univ a
    exact ha
  · intro S T hS hT heq
    have himage : R = f '' S ∩ f '' T := by
      rw [← Set.image_inter hf.1, ← heq, Set.image_preimage_eq _ hf.2]
    rcases hR.irreducible _ _ (f.image_isSubuniverse hS) (f.image_isSubuniverse hT) himage with h | h
    · left
      rw [h, Set.preimage_image_eq _ hf.1]
    · right
      rw [h, Set.preimage_image_eq _ hf.1]

theorem preimage_strict_of_surjective {R S : Set V} (f : U → V) (hf : Function.Surjective f)
    (hRS : R ⊂ S) : f ⁻¹' R ⊂ f ⁻¹' S :=
  Set.ssubset_iff_subset_ne.mpr ⟨Set.preimage_mono hRS.le,
    fun heq => hRS.ne (hf.preimage_injective heq)⟩

theorem preimage_least_cover_of_bijective (f : OperationHom u v) (hf : Function.Bijective f)
    {R S : Set V} (hleast : ∀ T, IsSubuniverse v T → R ⊂ T → S ⊆ T)
    {T : Set U} (hT : IsSubuniverse u T) (hstrict : f ⁻¹' R ⊂ T) :
    f ⁻¹' S ⊆ T := by
  have himage : R ⊂ f '' T := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨a, rfl⟩ := hf.2 b
      exact ⟨a, hstrict.le hb, rfl⟩
    · intro heq
      apply hstrict.ne
      rw [heq, Set.preimage_image_eq _ hf.1]
  intro a ha
  obtain ⟨b, hb, hba⟩ := hleast _ (f.image_isSubuniverse hT) himage ha
  exact hf.1 hba ▸ hb

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X Y : Type} {A : X → Type} {k : ℕ}

def renameRowEquiv (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) :
    (∀ i, A (parent (rename (c.scope i)))) ≃ (∀ i, A (c.scope i)) where
  toFun a i := castValue (hparent (c.scope i)) (a i)
  invFun a i := castValue (hparent (c.scope i)).symm (a i)
  left_inv := fun a => funext (fun i => castValue_symm_left (hparent (c.scope i)) (a i))
  right_inv := fun a => funext (fun i => castValue_symm_right (hparent (c.scope i)) (a i))

def renameRowHom (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) (w : ∀ x, (Fin k → A x) → A x) :
    OperationHom (Relations.productOperation (fun i => w (parent (rename (c.scope i)))))
      (Relations.productOperation (fun i => w (c.scope i))) where
  toFun := c.renameRowEquiv parent rename hparent
  map_operation := fun a => funext (fun i => castValue_operation w (hparent (c.scope i)) (fun q => a q i))

theorem renameRowEquiv_update (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (a : ∀ i, A (parent (rename (c.scope i)))) (i : c.Index) (b : A (parent (rename (c.scope i)))) :
    c.renameRowEquiv parent rename hparent (Function.update a i b) =
      Function.update (c.renameRowEquiv parent rename hparent a) i (castValue (hparent (c.scope i)) b) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [renameRowEquiv, Equiv.coe_fn_mk, Function.update_self]
  · simp only [renameRowEquiv, Equiv.coe_fn_mk, Function.update_of_ne hji]

theorem renamed_noDummy (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (hno : NoDummy c.relation) : NoDummy (c.renameVariables parent rename hparent).relation := by
  intro i
  obtain ⟨a, ha, b, hb⟩ := hno i
  let e := c.renameRowEquiv parent rename hparent
  refine ⟨e.symm a, ?_, castValue (hparent (c.scope i)).symm b, ?_⟩
  · change e (e.symm a) ∉ c.relation
    simpa only [Equiv.apply_symm_apply] using ha
  · change e (Function.update (e.symm a) i (castValue (hparent (c.scope i)).symm b)) ∈ c.relation
    rw [renameRowEquiv_update, Equiv.apply_symm_apply, castValue_symm_right]
    exact hb

theorem renamed_isCritical (c : Constraint X A) [DecidableEq c.Index]
    (parent : Y → X) (rename : X → Y) (hparent : ∀ x, parent (rename x) = x)
    (w : ∀ x, (Fin k → A x) → A x)
    (hR : IsCritical (fun i => w (c.scope i)) c.relation) :
    IsCritical (fun i => w (parent ((c.renameVariables parent rename hparent).scope i)))
      (c.renameVariables parent rename hparent).relation := by
  exact ⟨hR.meet_irreducible.preimage_of_bijective (c.renameRowHom parent rename hparent w)
    (c.renameRowEquiv parent rename hparent).bijective,
    c.renamed_noDummy parent rename hparent hR.no_dummy⟩

theorem renamed_cover_strict (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) {S : Set (∀ i, A (c.scope i))} (hS : c.relation ⊂ S) :
    (c.renameVariables parent rename hparent).relation ⊂
      ((c.withRelation S).renameVariables parent rename hparent).relation :=
  preimage_strict_of_surjective (c.renameRowEquiv parent rename hparent)
    (c.renameRowEquiv parent rename hparent).surjective hS

theorem renamed_cover_least (c : Constraint X A) (parent : Y → X) (rename : X → Y)
    (hparent : ∀ x, parent (rename x) = x) (w : ∀ x, (Fin k → A x) → A x)
    {S : Set (∀ i, A (c.scope i))}
    (hleast : ∀ T, IsSubuniverse (Relations.productOperation (fun i => w (c.scope i))) T → c.relation ⊂ T → S ⊆ T)
    {T : Set (∀ i, A (parent (rename (c.scope i))))}
    (hT : IsSubuniverse (Relations.productOperation (fun i => w (parent (rename (c.scope i))))) T)
    (hstrict : (c.renameVariables parent rename hparent).relation ⊂ T) :
    ((c.withRelation S).renameVariables parent rename hparent).relation ⊆ T :=
  preimage_least_cover_of_bijective (c.renameRowHom parent rename hparent w)
    (c.renameRowEquiv parent rename hparent).bijective hleast hT hstrict

end ImpDichotomy.CSP.Heterogeneous.Constraint
